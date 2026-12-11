/*
 * verify_3r_full128_attack.c
 * Zero-dependency C99 verifier for:
 *   1. Full 128-bit 3.0-round AES (independent 512-bit round keys, both finalMC=0 and finalMC=1)
 *      zero-key-guess 128-bit rk3 key recovery via Mobius curve intersections + 0->0 puncture identity,
 *      contrasted with sparse non-circulant S* (M*, r_flat=6) and 3-bit perturbed AES-3bit (r_flat=6).
 *   2. AES decryption-direction dual G_c^dec(u) clique spectrum (InvMixColumns c in {09,0B,0D,0E}).
 *
 * Build & run: gcc -O3 -Wall -Wextra verification/verify_3r_full128_attack.c -o verify_3r_attack && ./verify_3r_attack
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static uint8_t gf_mul[256][256];
static uint8_t gf_inv[256];
static uint8_t gf_div[256][256];

static void check(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "VERIFICATION FAILED: %s\n", msg);
        exit(1);
    }
}

static void init_gf(uint16_t poly) {
    for (int a = 0; a < 256; a++) {
        for (int b = 0; b < 256; b++) {
            uint16_t r = 0, aa = a, bb = b;
            while (bb) {
                if (bb & 1) r ^= aa;
                bb >>= 1;
                aa <<= 1;
                if (aa & 0x100) aa ^= poly;
            }
            gf_mul[a][b] = (uint8_t)r;
        }
    }
    gf_inv[0] = 0;
    for (int a = 1; a < 256; a++)
        for (int b = 1; b < 256; b++)
            if (gf_mul[a][b] == 1) { gf_inv[a] = (uint8_t)b; break; }
    for (int a = 0; a < 256; a++)
        for (int b = 1; b < 256; b++)
            gf_div[a][b] = gf_mul[a][gf_inv[b]];
}

static uint8_t apply_cols(const uint8_t cols[8], uint8_t x) {
    uint8_t y = 0;
    for (int i = 0; i < 8; i++) if ((x >> i) & 1) y ^= cols[i];
    return y;
}

static void mat_inv(const uint8_t cols[8], uint8_t inv_c[8]) {
    uint16_t rows[8] = {0};
    for (int r = 0; r < 8; r++) {
        for (int c = 0; c < 8; c++)
            if ((cols[c] >> r) & 1) rows[r] |= (1u << c);
        rows[r] |= (1u << (r + 8));
    }
    for (int col = 0; col < 8; col++) {
        int piv = col;
        while (piv < 8 && !((rows[piv] >> col) & 1)) piv++;
        check(piv < 8, "Singular matrix in mat_inv");
        uint16_t tmp = rows[col]; rows[col] = rows[piv]; rows[piv] = tmp;
        for (int r = 0; r < 8; r++)
            if (r != col && ((rows[r] >> col) & 1)) rows[r] ^= rows[col];
    }
    memset(inv_c, 0, 8);
    for (int r = 0; r < 8; r++) {
        uint8_t ir = (uint8_t)(rows[r] >> 8);
        for (int c = 0; c < 8; c++)
            if ((ir >> c) & 1) inv_c[c] |= (uint8_t)(1u << r);
    }
}

static const int SR[16]     = {0,5,10,15, 4,9,14,3, 8,13,2,7, 12,1,6,11};
static const int INV_SR[16] = {0,13,10,7, 4,1,14,11, 8,5,2,15, 12,9,6,3};

static void mc_col(const uint8_t in[4], uint8_t out[4]) {
    out[0] = gf_mul[2][in[0]] ^ gf_mul[3][in[1]] ^ in[2] ^ in[3];
    out[1] = in[0] ^ gf_mul[2][in[1]] ^ gf_mul[3][in[2]] ^ in[3];
    out[2] = in[0] ^ in[1] ^ gf_mul[2][in[2]] ^ gf_mul[3][in[3]];
    out[3] = gf_mul[3][in[0]] ^ in[1] ^ in[2] ^ gf_mul[2][in[3]];
}

static void inv_mc_col(const uint8_t in[4], uint8_t out[4]) {
    out[0] = gf_mul[0x0E][in[0]] ^ gf_mul[0x0B][in[1]] ^ gf_mul[0x0D][in[2]] ^ gf_mul[0x09][in[3]];
    out[1] = gf_mul[0x09][in[0]] ^ gf_mul[0x0E][in[1]] ^ gf_mul[0x0B][in[2]] ^ gf_mul[0x0D][in[3]];
    out[2] = gf_mul[0x0D][in[0]] ^ gf_mul[0x09][in[1]] ^ gf_mul[0x0E][in[2]] ^ gf_mul[0x0B][in[3]];
    out[3] = gf_mul[0x0B][in[0]] ^ gf_mul[0x0D][in[1]] ^ gf_mul[0x09][in[2]] ^ gf_mul[0x0E][in[3]];
}

static void enc_3r(const uint8_t sbox[256], const uint8_t rks[4][16], const uint8_t pt[16], uint8_t ct[16], int final_mc) {
    uint8_t st[16], nxt[16];
    for (int i = 0; i < 16; i++) st[i] = pt[i] ^ rks[0][i];
    for (int r = 1; r <= 3; r++) {
        for (int i = 0; i < 16; i++) st[i] = sbox[st[i]];
        for (int i = 0; i < 16; i++) nxt[i] = st[SR[i]];
        if (r < 3 || final_mc) {
            for (int c = 0; c < 4; c++) mc_col(&nxt[4*c], &st[4*c]);
        } else {
            memcpy(st, nxt, 16);
        }
        for (int i = 0; i < 16; i++) st[i] ^= rks[r][i];
    }
    memcpy(ct, st, 16);
}

typedef struct {
    int is_aff;
    uint8_t A, B, P;
    int size;
} Mobius;

static int eval_mobius(const Mobius *m, uint8_t x) {
    if (m->is_aff) return gf_mul[m->A][x] ^ m->B;
    if (x == m->P) return -1;
    return gf_div[gf_mul[m->A][x] ^ m->B][x ^ m->P];
}

static Mobius fit_mobius(const uint8_t tbl[256], const uint8_t *pts, int sz) {
    Mobius m = {0, 0, 0, 0, sz};
    uint8_t Aa = gf_div[tbl[pts[0]] ^ tbl[pts[1]]][pts[0] ^ pts[1]];
    uint8_t Ba = tbl[pts[0]] ^ gf_mul[Aa][pts[0]];
    int aff = 1;
    for (int i = 0; i < sz; i++) {
        if ((gf_mul[Aa][pts[i]] ^ Ba) != tbl[pts[i]]) { aff = 0; break; }
    }
    if (aff) { m.is_aff = 1; m.A = Aa; m.B = Ba; return m; }
    uint8_t rows[3][4];
    for (int i = 0; i < 3; i++) {
        uint8_t x = pts[i], y = tbl[x];
        rows[i][0] = x; rows[i][1] = 1; rows[i][2] = y; rows[i][3] = gf_mul[x][y];
    }
    for (int c = 0; c < 3; c++) {
        uint8_t iv = gf_inv[rows[c][c]];
        for (int j = 0; j < 4; j++) rows[c][j] = gf_mul[rows[c][j]][iv];
        for (int r = 0; r < 3; r++) {
            if (r != c) {
                uint8_t f = rows[r][c];
                for (int j = 0; j < 4; j++) rows[r][j] ^= gf_mul[f][rows[c][j]];
            }
        }
    }
    m.A = rows[0][3]; m.B = rows[1][3]; m.P = rows[2][3];
    return m;
}

static int comb4(int n) {
    if (n < 4) return 0;
    return n * (n - 1) * (n - 2) * (n - 3) / 24;
}

static int find_cliques(const uint8_t tbl[256], int min_sz, Mobius out_mobs[64]) {
    uint8_t buckets[256][32];
    uint8_t bcnt[256];
    uint8_t cl_pts[64][32];
    int cl_sz[64];
    int ncl = 0;

    for (int x1 = 0; x1 < 256; x1++) {
        uint8_t y1 = tbl[x1];
        for (int x2 = x1 + 1; x2 < 256; x2++) {
            uint8_t y2 = tbl[x2];
            if (y1 == y2) continue;
            memset(bcnt, 0, sizeof(bcnt));
            for (int x = 0; x < 256; x++) {
                if (x == x1 || x == x2) continue;
                uint8_t yx = tbl[x];
                if (yx == y1 || yx == y2) continue;
                uint8_t v = gf_mul[gf_mul[x ^ x1][yx ^ y2]][gf_inv[gf_mul[x ^ x2][yx ^ y1]]];
                if (bcnt[v] < 32) buckets[v][bcnt[v]++] = (uint8_t)x;
            }
            for (int v = 0; v < 256; v++) {
                if (bcnt[v] + 2 >= min_sz) {
                    int ok = 1;
                    for (int k = 0; k < bcnt[v]; k++) {
                        if (buckets[v][k] < x2) { ok = 0; break; }
                    }
                    if (!ok) continue;
                    if (ncl < 64) {
                        cl_pts[ncl][0] = (uint8_t)x1;
                        cl_pts[ncl][1] = (uint8_t)x2;
                        for (int k = 0; k < bcnt[v]; k++) cl_pts[ncl][2 + k] = buckets[v][k];
                        cl_sz[ncl] = bcnt[v] + 2;
                        out_mobs[ncl] = fit_mobius(tbl, cl_pts[ncl], cl_sz[ncl]);
                        ncl++;
                    }
                }
            }
        }
    }
    return ncl;
}

static uint64_t rng_state = 0x20261212ABCDEF01ULL;
static uint8_t rand_byte(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return (uint8_t)(x & 0xFF);
}

typedef struct {
    int rk3_ok;
    int perfect_128;
    int k0_ok;
    double avg_cps;
} SuiteResult;

static SuiteResult run_attack_suite(const char *label, const uint8_t sbox[256], const uint8_t aff_cols[8],
                                    const uint8_t aff_inv[8], uint8_t c_aff, int final_mc, int trials, int max_attempts) {
    int total_rk3_ok = 0, total_k0_ok = 0, perfect_128 = 0, total_cps = 0;
    for (int tr = 0; tr < trials; tr++) {
        uint8_t rks[4][16];
        for (int r = 0; r < 4; r++)
            for (int i = 0; i < 16; i++) rks[r][i] = rand_byte();

        uint8_t target_rk3_pre_sr[16];
        if (final_mc) {
            uint8_t tmp[16];
            for (int c = 0; c < 4; c++) inv_mc_col(&rks[3][4*c], &tmp[4*c]);
            for (int i = 0; i < 16; i++) target_rk3_pre_sr[SR[i]] = tmp[i];
        } else {
            for (int i = 0; i < 16; i++) target_rk3_pre_sr[SR[i]] = rks[3][i];
        }

        uint8_t rec_rk3_pre_sr[16];
        int has_rec[16] = {0};
        int k0_hits = 0;

        for (int col = 0; col < 4; col++) {
            int p_pos = 4 * col;
            int best_D = -1, best_k0 = -1, best_score = -1;
            uint8_t best_gammas[4] = {0};
            int best_has[4] = {0};

            for (int attempt = 0; attempt < max_attempts; attempt++) {
                total_cps += (attempt == 0 && col > 0) ? 255 : 256; /* share all-zero plaintext across col 0..3 */
                uint8_t y_tbl[4][256];
                for (int x = 0; x < 256; x++) {
                    uint8_t pt[16] = {0}, ct[16], st[16];
                    pt[p_pos] = (uint8_t)x;
                    if (attempt > 0) pt[(p_pos + 5) % 16] = (uint8_t)attempt;
                    enc_3r(sbox, rks, pt, ct, final_mc);
                    if (final_mc) {
                        for (int c = 0; c < 4; c++) inv_mc_col(&ct[4*c], &st[4*c]);
                    } else {
                        memcpy(st, ct, 16);
                    }
                    for (int row = 0; row < 4; row++) {
                        int ct_pos = INV_SR[4 * col + row];
                        y_tbl[row][x] = apply_cols(aff_inv, st[ct_pos]);
                    }
                }

                int x_pair_votes[256][256];
                memset(x_pair_votes, 0, sizeof(x_pair_votes));
                int best_y[4][256];
                int best_y_w[4][256];
                memset(best_y_w, 0, sizeof(best_y_w));

                for (int row = 0; row < 4; row++) {
                    Mobius mobs[64];
                    int nm = find_cliques(y_tbl[row], 10, mobs);
                    static int v2d[256][256];
                    memset(v2d, 0, sizeof(v2d));
                    for (int i = 0; i < nm; i++) {
                        for (int j = i + 1; j < nm; j++) {
                            int w = comb4(mobs[i].size) + comb4(mobs[j].size);
                            for (int x = 0; x < 256; x++) {
                                int v1 = eval_mobius(&mobs[i], (uint8_t)x);
                                int v2 = eval_mobius(&mobs[j], (uint8_t)x);
                                if (v1 >= 0 && v1 == v2) v2d[x][v1] += w;
                            }
                        }
                    }
                    int tx[8], tw[8];
                    int ntop = 0;
                    for (int x = 0; x < 256; x++) {
                        int b_y = -1, b_w = 0;
                        for (int y = 0; y < 256; y++) {
                            if (v2d[x][y] > b_w) { b_w = v2d[x][y]; b_y = y; }
                        }
                        best_y[row][x] = b_y;
                        best_y_w[row][x] = b_w;
                        if (b_w > 0) {
                            int pos = ntop < 8 ? ntop++ : 7;
                            if (pos == 7 && b_w <= tw[7]) continue;
                            tx[pos] = x; tw[pos] = b_w;
                            while (pos > 0 && tw[pos] > tw[pos - 1]) {
                                int t = tw[pos]; tw[pos] = tw[pos-1]; tw[pos-1] = t;
                                t = tx[pos]; tx[pos] = tx[pos-1]; tx[pos-1] = t;
                                pos--;
                            }
                        }
                    }
                    for (int i = 0; i < ntop; i++) {
                        for (int j = 0; j < ntop; j++) {
                            if (i == j) continue;
                            int xD = tx[i], xK = tx[j];
                            int bonus = (y_tbl[row][xD] == best_y[row][xK]) ? 100000 : 0;
                            x_pair_votes[xD][xK] += tw[i] + tw[j] + bonus;
                        }
                    }
                }

                int D_rec = -1, k0_rec = -1, best_pw = 0;
                for (int a = 0; a < 256; a++)
                    for (int b = 0; b < 256; b++)
                        if (a != b && x_pair_votes[a][b] > best_pw) { best_pw = x_pair_votes[a][b]; D_rec = a; k0_rec = b; }

                int punc_hits = 0;
                if (D_rec >= 0) {
                    for (int row = 0; row < 4; row++)
                        if (best_y_w[row][k0_rec] > 0 && y_tbl[row][D_rec] == best_y[row][k0_rec]) punc_hits++;
                }
                if (best_pw > best_score) {
                    best_score = best_pw; best_D = D_rec; best_k0 = k0_rec;
                    for (int row = 0; row < 4; row++) {
                        best_has[row] = (D_rec >= 0 && best_y_w[row][D_rec] > 0);
                        if (best_has[row]) best_gammas[row] = (uint8_t)best_y[row][D_rec];
                    }
                }
                if (punc_hits >= 3) break;
            }

            if (best_D < 0) continue;
            if (best_k0 == rks[0][p_pos]) k0_hits++;
            for (int row = 0; row < 4; row++) {
                if (best_has[row]) {
                    rec_rk3_pre_sr[4 * col + row] = apply_cols(aff_cols, best_gammas[row]) ^ c_aff;
                    has_rec[4 * col + row] = 1;
                }
            }
        }

        int ok_bytes = 0;
        for (int i = 0; i < 16; i++)
            if (has_rec[i] && rec_rk3_pre_sr[i] == target_rk3_pre_sr[i]) ok_bytes++;
        total_rk3_ok += ok_bytes;
        total_k0_ok += k0_hits;
        if (ok_bytes == 16) perfect_128++;
    }
    SuiteResult res = {total_rk3_ok, perfect_128, total_k0_ok, (double)total_cps / trials};
    printf("  %-26s (finalMC=%d, %2d keys, avg %6.1f CPs): rk3=%3d/%3d (%.1f%%), perfect 128b=%2d/%2d, k0=%2d/%2d\n",
           label, final_mc, trials, res.avg_cps, total_rk3_ok, 16 * trials,
           100.0 * total_rk3_ok / (16.0 * trials), perfect_128, trials, total_k0_ok, 4 * trials);
    return res;
}

static void verify_decryption_dual(void) {
    printf("\n=== [2] AES DECRYPTION-DIRECTION DUAL G_c^dec(u) (Aff_lin^-1 col0=0x4A) ===\n");
    uint8_t dec_cols[8];
    for (int i = 0; i < 8; i++) dec_cols[i] = (uint8_t)(((0x4A << i) | (0x4A >> (8 - i))) & 0xFF);
    const uint8_t invmc_c[4] = {0x09, 0x0B, 0x0D, 0x0E};
    const int exp_max[4] = {10, 14, 10, 11};
    const int exp_sec[4] = {10, 10, 10, 11};
    for (int ci = 0; ci < 4; ci++) {
        uint8_t c = invmc_c[ci];
        int cnt[256] = {0};
        for (int u = 1; u < 256; u++) {
            uint8_t g = apply_cols(dec_cols, gf_inv[gf_mul[c][apply_cols(dec_cols, (uint8_t)u)]]);
            cnt[gf_mul[u][g]]++;
        }
        int m1 = 0, m2 = 0, mu1 = 0, mu2 = 0;
        for (int mu = 0; mu < 256; mu++) {
            if (cnt[mu] > m1) { m2 = m1; mu2 = mu1; m1 = cnt[mu]; mu1 = mu; }
            else if (cnt[mu] > m2) { m2 = cnt[mu]; mu2 = mu; }
        }
        check(m1 == exp_max[ci] && m2 == exp_sec[ci], "Decryption dual G_c^dec clique mismatch");
        printf("  [PASS] InvMC c=0x%02X: top-2 G_c^dec(u) cliques = (0x%02X:%d, 0x%02X:%d)\n", c, mu1, m1, mu2, m2);
    }
}

int main(void) {
    init_gf(0x11B);
    uint8_t aes_cols[8], aes_inv[8], s_aes[256];
    for (int i = 0; i < 8; i++) aes_cols[i] = (uint8_t)(((0x1F << i) | (0x1F >> (8 - i))) & 0xFF);
    mat_inv(aes_cols, aes_inv);
    for (int x = 0; x < 256; x++) s_aes[x] = apply_cols(aes_cols, gf_inv[x]) ^ 0x63;

    uint8_t mstar_cols[8] = {0x50, 0x0C, 0x81, 0x02, 0x04, 0xA0, 0xC2, 0x31}, mstar_inv[8], s_star[256];
    mat_inv(mstar_cols, mstar_inv);
    for (int x = 0; x < 256; x++) s_star[x] = apply_cols(mstar_cols, gf_inv[x]) ^ 0x0A;

    uint8_t aes3_cols[8], aes3_inv[8], s_aes3[256];
    memcpy(aes3_cols, aes_cols, 8);
    aes3_cols[0] ^= (1 << 1); aes3_cols[3] ^= (1 << 4); aes3_cols[5] ^= (1 << 6);
    mat_inv(aes3_cols, aes3_inv);
    for (int x = 0; x < 256; x++) s_aes3[x] = apply_cols(aes3_cols, gf_inv[x]) ^ 0x63;

    printf("=== [1] FULL 128-BIT 3.0R ZERO-KEY-GUESS INTERSECTION ATTACK (INDEPENDENT 512-BIT KEYS) ===\n");
    SuiteResult r0 = run_attack_suite("Official AES (0x1F, r=4)", s_aes, aes_cols, aes_inv, 0x63, 0, 20, 3);
    SuiteResult r1 = run_attack_suite("Official AES (0x1F, r=4)", s_aes, aes_cols, aes_inv, 0x63, 1, 20, 3);
    SuiteResult rs = run_attack_suite("Sparse S* (M*, r=6)",      s_star, mstar_cols, mstar_inv, 0x0A, 0, 20, 2);
    SuiteResult r3 = run_attack_suite("3-Bit AES-3bit (r=6)",     s_aes3, aes3_cols, aes3_inv, 0x63, 0, 20, 2);

    check(r0.rk3_ok == 320 && r0.perfect_128 == 20 && r0.k0_ok == 80, "AES finalMC=0 did not hit 100%");
    check(r1.rk3_ok == 320 && r1.perfect_128 == 20 && r1.k0_ok == 80, "AES finalMC=1 did not hit 100%");
    check(rs.rk3_ok == 0 && rs.perfect_128 == 0 && rs.k0_ok == 0, "Sparse S* non-zero recovery");
    check(r3.rk3_ok == 0 && r3.perfect_128 == 0 && r3.k0_ok == 0, "AES-3bit non-zero recovery");

    verify_decryption_dual();
    printf("\nALL_3R_FULL128_AND_DUAL_CHECKS=PASS\n");
    return 0;
}
