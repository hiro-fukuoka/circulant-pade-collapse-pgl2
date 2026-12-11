/*
 * cr_exact_engine.c
 * Exact O(256^3) Exhaustive Cross-Ratio Engine over all C(256,4) = 174,792,640
 * unordered quadruples.
 *
 * Reproduces:
 *   1. Exact 1.0R, 1.5R, 2.0R, 2.5R, 3.0R single-byte iterated AES (bijective),
 *      and full 128-bit 3.0R AES-128 (distinct-output quadruples) cross-ratio
 *      counts for AES, AES-NC (ARIA B), S* (8-XOR M*), AES-3bit, SM4 outer/full,
 *      and CLEFIA S1 (RFC 6114).
 *   2. Exact empirical baseline across N=500 uniform random 8-bit bijections
 *      relative to theoretical E_rand[#CR] = C(256,4)/254 = 688,160 (exact)
 *      and sigma_binom = 827.92.
 *
 * Build & Run:
 *   gcc -O3 -Wall -Wextra verification/cr_exact_engine.c -o cr_exact_engine -lm
 *   ./cr_exact_engine
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef struct {
    uint8_t mul[256][256];
    uint8_t inv[256];
    uint8_t div[256][256];
} GF256;

static void init_gf(GF256 *gf, uint16_t poly) {
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            uint16_t r = 0, aa = (uint16_t)a, bb = (uint16_t)b;
            while (bb) {
                if (bb & 1) r ^= aa;
                bb >>= 1;
                aa <<= 1;
                if (aa & 0x100) aa ^= poly;
            }
            gf->mul[a][b] = (uint8_t)r;
        }
    }
    gf->inv[0] = 0;
    for (int a = 1; a < 256; a++) {
        for (int b = 1; b < 256; b++) {
            if (gf->mul[a][b] == 1) {
                gf->inv[a] = (uint8_t)b;
                break;
            }
        }
    }
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            gf->div[a][b] = gf->mul[a][gf->inv[b]];
        }
    }
}

static uint64_t exact_cr_count(const GF256 *gf, const uint8_t S[256]) {
    uint64_t total = 0;
    uint16_t cnt[256];
    for (int x1 = 0; x1 < 256; x1++) {
        uint8_t sx1 = S[x1];
        for (int x2 = x1 + 1; x2 < 256; x2++) {
            uint8_t sx2 = S[x2];
            memset(cnt, 0, sizeof(cnt));
            for (int x = 0; x < 256; x++) {
                if (x == x1 || x == x2) continue;
                uint8_t num = gf->mul[(uint8_t)(x ^ x1)][(uint8_t)(S[x] ^ sx2)];
                uint8_t den = gf->mul[(uint8_t)(x ^ x2)][(uint8_t)(S[x] ^ sx1)];
                cnt[gf->div[num][den]]++;
            }
            for (int v = 0; v < 256; v++) {
                uint64_t c = cnt[v];
                if (c >= 2) total += c * (c - 1) / 2;
            }
        }
    }
    if (total % 6 != 0) {
        fprintf(stderr, "FATAL: total %% 6 != 0 (%llu)\n", (unsigned long long)total);
        exit(1);
    }
    return total / 6;
}

static uint8_t apply_cols(const uint8_t cols[8], uint8_t x) {
    uint8_t y = 0;
    for (int i = 0; i < 8; i++) {
        if ((x >> i) & 1) y ^= cols[i];
    }
    return y;
}

static uint8_t rol8(uint8_t v, int r) {
    r &= 7;
    return (uint8_t)((v << r) | (v >> (8 - r)));
}

/* Standard FIPS-197 AES-128 3-round encryption (16-byte state) */
static void aes_key_expand_3r(const uint8_t key[16], const uint8_t sbox[256], uint8_t rk[4][16]) {
    static const uint8_t rcon[4] = {0x01, 0x02, 0x04, 0x08};
    memcpy(rk[0], key, 16);
    for (int r = 1; r <= 3; r++) {
        uint8_t t[4] = {
            (uint8_t)(sbox[rk[r-1][13]] ^ rcon[r-1]),
            sbox[rk[r-1][14]],
            sbox[rk[r-1][15]],
            sbox[rk[r-1][12]]
        };
        for (int i = 0; i < 4; i++) rk[r][i] = rk[r-1][i] ^ t[i];
        for (int i = 4; i < 16; i++) rk[r][i] = rk[r-1][i] ^ rk[r][i-4];
    }
}

static void aes_3r_encrypt(const GF256 *gf, const uint8_t sbox[256], const uint8_t rk[4][16], const uint8_t pt[16], uint8_t ct[16]) {
    uint8_t st[16], tmp[16];
    static const int sr[16] = {0,5,10,15, 4,9,14,3, 8,13,2,7, 12,1,6,11};
    for (int i = 0; i < 16; i++) st[i] = pt[i] ^ rk[0][i];
    for (int r = 1; r <= 3; r++) {
        for (int i = 0; i < 16; i++) st[i] = sbox[st[i]];
        for (int i = 0; i < 16; i++) tmp[i] = st[sr[i]];
        for (int c = 0; c < 4; c++) {
            uint8_t a0 = tmp[4*c+0], a1 = tmp[4*c+1], a2 = tmp[4*c+2], a3 = tmp[4*c+3];
            st[4*c+0] = gf->mul[2][a0] ^ gf->mul[3][a1] ^ a2 ^ a3;
            st[4*c+1] = a0 ^ gf->mul[2][a1] ^ gf->mul[3][a2] ^ a3;
            st[4*c+2] = a0 ^ a1 ^ gf->mul[2][a2] ^ gf->mul[3][a3];
            st[4*c+3] = gf->mul[3][a0] ^ a1 ^ a2 ^ gf->mul[2][a3];
        }
        for (int i = 0; i < 16; i++) st[i] ^= rk[r][i];
    }
    memcpy(ct, st, 16);
}

static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static void print_row(const char *lbl, double val) {
    const double E_RAND = 688160.0;
    const double SIGMA_BINOM = sqrt(688160.0 * 253.0 / 254.0);
    double ex = val - E_RAND;
    printf("  %-52s: %10.1f | excess=%+9.1f | z=%+7.2f sigma\n", lbl, val, ex, ex / SIGMA_BINOM);
}

int main(int argc, char **argv) {
    GF256 gf_aes, gf_sm4, gf_clef;
    init_gf(&gf_aes, 0x11B);
    init_gf(&gf_sm4, 0x1F5);
    init_gf(&gf_clef, 0x11D);

    uint8_t id[256];
    for (int i = 0; i < 256; i++) id[i] = (uint8_t)i;
    if (exact_cr_count(&gf_aes, id) != 174792640ULL) {
        fprintf(stderr, "Identity sanity check failed!\n");
        return 1;
    }

    uint8_t aes_cols[8], sm4_cols[8], aes3_cols[8];
    for (int i = 0; i < 8; i++) {
        aes_cols[i] = rol8(0x1F, i);
        sm4_cols[i] = rol8(0xCB, i);
        aes3_cols[i] = aes_cols[i];
    }
    aes3_cols[0] ^= (1 << 1);
    aes3_cols[3] ^= (1 << 4);
    aes3_cols[5] ^= (1 << 6);

    const uint8_t aria_B[8] = {0xAC, 0xC5, 0x12, 0xCF, 0x5B, 0x5F, 0x85, 0xEE};
    const uint8_t mstar[8]  = {0x50, 0x0C, 0x81, 0x02, 0x04, 0xA0, 0xC2, 0x31};
    const uint8_t clef_f[8] = {0x69, 0x10, 0x1C, 0x84, 0xC4, 0x0A, 0x4E, 0x01};
    const uint8_t clef_g[8] = {0x40, 0x84, 0x01, 0xA0, 0x2A, 0x18, 0x61, 0x02};

    uint8_t s_aes[256], s_nc[256], s_star[256], s_aes3[256], s_sm4o[256], s_sm4f[256], s_clef[256];
    for (int x = 0; x < 256; x++) {
        s_aes[x]  = apply_cols(aes_cols, gf_aes.inv[x]) ^ 0x63;
        s_nc[x]   = apply_cols(aria_B, gf_aes.inv[x]) ^ 0x63;
        s_star[x] = apply_cols(mstar, gf_aes.inv[x]) ^ 0x0A;
        s_aes3[x] = apply_cols(aes3_cols, gf_aes.inv[x]) ^ 0x63;
        s_sm4o[x] = apply_cols(sm4_cols, gf_sm4.inv[x]) ^ 0xD3;
        s_sm4f[x] = apply_cols(sm4_cols, gf_sm4.inv[apply_cols(sm4_cols, (uint8_t)x) ^ 0xD3]) ^ 0xD3;
        s_clef[x] = apply_cols(clef_g, gf_clef.inv[apply_cols(clef_f, (uint8_t)x) ^ 0x1E]) ^ 0x69;
    }

    printf("=== [1] EXACT 1.0R - 3.0R CROSS-RATIO COUNTS (vs E_rand=688,160, sigma_binom=827.92) ===\n");
    print_row("1.0R AES (circulant 0x1F, r_flat=4)", (double)exact_cr_count(&gf_aes, s_aes));

    uint8_t tbl[256];
    for (int x = 0; x < 256; x++) tbl[x] = gf_aes.inv[gf_aes.mul[0x02][s_aes[x ^ 0x3A]] ^ 0x91];
    print_row("1.5R AES (MC(02), key A: k0=0x3A, k1=0x91)", (double)exact_cr_count(&gf_aes, tbl));
    for (int x = 0; x < 256; x++) tbl[x] = gf_aes.inv[gf_aes.mul[0x03][s_aes[x ^ 0xE7]] ^ 0x44];
    print_row("1.5R AES (MC(03), key B: k0=0xE7, k1=0x44)", (double)exact_cr_count(&gf_aes, tbl));

    const uint8_t keys6[6] = {0x00, 0x17, 0x5B, 0x91, 0xC4, 0xE8};
    uint64_t sum_aes2 = 0, min_a2 = ~0ULL, max_a2 = 0;
    uint64_t sum_nc2 = 0, sum_ms2 = 0, sum_a32 = 0, sum_sm4f2 = 0, sum_aes3r = 0;
    for (int i = 0; i < 6; i++) {
        uint8_t k1 = keys6[i];
        uint8_t k2 = (uint8_t)(k1 ^ 0x52);
        for (int x = 0; x < 256; x++) tbl[x] = s_aes[gf_aes.mul[0x02][s_aes[x]] ^ k1];
        uint64_t c = exact_cr_count(&gf_aes, tbl);
        sum_aes2 += c;
        if (c < min_a2) min_a2 = c;
        if (c > max_a2) max_a2 = c;

        for (int x = 0; x < 256; x++) tbl[x] = s_nc[gf_aes.mul[0x02][s_nc[x]] ^ k1];
        sum_nc2 += exact_cr_count(&gf_aes, tbl);

        for (int x = 0; x < 256; x++) tbl[x] = s_star[gf_aes.mul[0x02][s_star[x]] ^ k1];
        sum_ms2 += exact_cr_count(&gf_aes, tbl);

        for (int x = 0; x < 256; x++) tbl[x] = s_aes3[gf_aes.mul[0x02][s_aes3[x]] ^ k1];
        sum_a32 += exact_cr_count(&gf_aes, tbl);

        for (int x = 0; x < 256; x++) tbl[x] = s_sm4f[s_sm4f[x] ^ k1];
        sum_sm4f2 += exact_cr_count(&gf_sm4, tbl);

        for (int x = 0; x < 256; x++) tbl[x] = s_aes[gf_aes.mul[0x03][s_aes[gf_aes.mul[0x02][s_aes[x]] ^ k1]] ^ k2];
        sum_aes3r += exact_cr_count(&gf_aes, tbl);
    }
    printf("  2.0R AES (c=0x02, 6 keys range [%llu..%llu])\n", (unsigned long long)min_a2, (unsigned long long)max_a2);
    print_row("2.0R AES (c=0x02, mean of 6 keys)", (double)sum_aes2 / 6.0);

    for (int x = 0; x < 256; x++) tbl[x] = s_aes[gf_aes.mul[0x03][s_aes[x]] ^ 0x91];
    print_row("2.0R AES (c=0x03, k1=0x91)", (double)exact_cr_count(&gf_aes, tbl));
    for (int x = 0; x < 256; x++) tbl[x] = s_aes[gf_aes.mul[0x01][s_aes[x]] ^ 0x91];
    print_row("2.0R AES (c=0x01, k1=0x91)", (double)exact_cr_count(&gf_aes, tbl));

    for (int x = 0; x < 256; x++) tbl[x] = gf_aes.inv[gf_aes.mul[0x03][s_aes[gf_aes.mul[0x02][s_aes[x]] ^ 0x91]] ^ 0xC3];
    print_row("2.5R AES (c1=02, c2=03, k1=0x91, k2=0xC3)", (double)exact_cr_count(&gf_aes, tbl));

    for (int x = 0; x < 256; x++) tbl[x] = s_aes[gf_aes.mul[0x03][s_aes[gf_aes.mul[0x02][s_aes[x]] ^ 0x91]] ^ 0xC3];
    print_row("3.0R AES single-byte S3 (2.5R + Aff, k1=91,k2=C3)", (double)exact_cr_count(&gf_aes, tbl));
    print_row("3.0R AES single-byte S3 (mean of 6 key pairs)", (double)sum_aes3r / 6.0);

    /* Full 3.0R 128-bit AES-128 (FIPS-197 key 000102...0f, 1 active byte -> byte 0, distinct-output quadruples) */
    uint8_t key128[16], pt[16], ct[16], rk[4][16];
    for (int i = 0; i < 16; i++) { key128[i] = (uint8_t)i; pt[i] = 0; }
    aes_key_expand_3r(key128, s_aes, rk);
    for (int x = 0; x < 256; x++) {
        pt[0] = (uint8_t)x;
        aes_3r_encrypt(&gf_aes, s_aes, rk, pt, ct);
        tbl[x] = ct[0];
    }
    uint64_t tot6_3r = 0, dist6_3r = 0;
    uint16_t cnt3[256], ycnt[256];
    for (int x1 = 0; x1 < 256; x1++) {
        uint8_t y1 = tbl[x1];
        for (int x2 = x1 + 1; x2 < 256; x2++) {
            uint8_t y2 = tbl[x2];
            if (y1 == y2) continue;
            memset(cnt3, 0, sizeof(cnt3));
            memset(ycnt, 0, sizeof(ycnt));
            uint64_t valid_pts = 0;
            for (int x = 0; x < 256; x++) {
                if (x == x1 || x == x2) continue;
                uint8_t y = tbl[x];
                if (y == y1 || y == y2) continue;
                valid_pts++;
                ycnt[y]++;
                uint8_t num = gf_aes.mul[(uint8_t)(x ^ x1)][(uint8_t)(y ^ y2)];
                uint8_t den = gf_aes.mul[(uint8_t)(x ^ x2)][(uint8_t)(y ^ y1)];
                cnt3[gf_aes.div[num][den]]++;
            }
            uint64_t same_y_pairs = 0;
            for (int y = 0; y < 256; y++) {
                if (ycnt[y] >= 2) same_y_pairs += (uint64_t)ycnt[y] * (ycnt[y] - 1) / 2;
            }
            dist6_3r += valid_pts * (valid_pts - 1) / 2 - same_y_pairs;
            for (int v = 0; v < 256; v++) {
                uint64_t c = cnt3[v];
                if (c >= 2) tot6_3r += c * (c - 1) / 2;
            }
        }
    }
    uint64_t cr_3r_full = tot6_3r / 6;
    uint64_t dist_3r_full = dist6_3r / 6;
    double exp_3r_full = (double)dist_3r_full / 254.0;
    double sd_3r_full = sqrt(exp_3r_full * (253.0 / 254.0));
    printf("  %-52s: %10llu / %llu dist-out (exp %.1f, excess=%+.1f, z=%+.2f sigma)\n",
           "3.0R AES full 128-bit (byte 0, distinct outputs)",
           (unsigned long long)cr_3r_full, (unsigned long long)dist_3r_full,
           exp_3r_full, (double)cr_3r_full - exp_3r_full,
           ((double)cr_3r_full - exp_3r_full) / sd_3r_full);

    print_row("1.0R Non-Circulant AES-NC (ARIA B, r_flat=6)", (double)exact_cr_count(&gf_aes, s_nc));
    print_row("2.0R Non-Circulant AES-NC (c=0x02, mean of 6 keys)", (double)sum_nc2 / 6.0);
    print_row("1.0R Sparse Non-Circulant S* (M*, r_flat=6)", (double)exact_cr_count(&gf_aes, s_star));
    print_row("2.0R Sparse Non-Circulant S* (c=0x02, mean 6 keys)", (double)sum_ms2 / 6.0);
    print_row("1.0R 3-Bit Perturbed AES-3bit (r_flat=6)", (double)exact_cr_count(&gf_aes, s_aes3));
    print_row("2.0R 3-Bit Perturbed AES-3bit (c=0x02, mean 6 keys)", (double)sum_a32 / 6.0);
    print_row("1.0R SM4 outer half (A o inv, r_flat=3)", (double)exact_cr_count(&gf_sm4, s_sm4o));
    print_row("1.0R SM4 FULL (double-affine)", (double)exact_cr_count(&gf_sm4, s_sm4f));
    print_row("2.0R SM4 FULL (mean of 6 keys)", (double)sum_sm4f2 / 6.0);
    print_row("1.0R CLEFIA S1 (RFC 6114, double-affine non-circ)", (double)exact_cr_count(&gf_clef, s_clef));

    int N = (argc > 1) ? atoi(argv[1]) : 500;
    uint64_t rng = 2026120712345ULL;
    double sum = 0.0, sum_sq = 0.0;
    uint64_t min_c = ~0ULL, max_c = 0;
    for (int t = 0; t < N; t++) {
        uint8_t perm[256];
        for (int i = 0; i < 256; i++) perm[i] = (uint8_t)i;
        for (int i = 255; i > 0; i--) {
            int j = (int)(xorshift64(&rng) % (uint64_t)(i + 1));
            uint8_t tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        uint64_t c = exact_cr_count(&gf_aes, perm);
        if (c < min_c) min_c = c;
        if (c > max_c) max_c = c;
        double diff = (double)c - 688160.0;
        sum += diff;
        sum_sq += diff * diff;
    }
    double mean = 688160.0 + sum / N;
    double sd = sqrt((sum_sq - (sum * sum) / N) / (N - 1));
    printf("\n=== [2] RANDOM 8-BIT BIJECTION BASELINE (N=%d) ===\n", N);
    printf("  Theoretical E[CR] = 688160.00, Binomial sigma = 827.92\n");
    printf("  Empirical Mean    = %.2f (diff = %.2f)\n", mean, mean - 688160.0);
    printf("  Empirical StdDev  = %.2f (ratio vs binom = %.3fx)\n", sd, sd / 827.92);
    printf("  Min = %llu, Max = %llu\n", (unsigned long long)min_c, (unsigned long long)max_c);
    return 0;
}
