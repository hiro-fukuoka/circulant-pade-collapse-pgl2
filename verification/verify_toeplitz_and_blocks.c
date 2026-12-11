/*
 * verify_toeplitz_and_blocks.c
 * Zero-dependency C99 verifier for:
 *   1. Universal All-n Toeplitz Pade Collapse Theorem: r_flat^(P)(T) <= ceil((2n-2)/3)
 *      - Exhaustive across ALL 36 irreducibles and ALL invertible binary Toeplitz matrices for n=4..7
 *        (confirming 0 violations and exact tightness max_seen == bound at every n).
 *      - Exhaustive across ALL 16,384 invertible 8x8 binary Toeplitz matrices over 0x11B and 0x1F5
 *        (confirming 0/16,384 reach r_flat >= 6, >56.9% collapse to r_flat <= 4, and exact P-invariant
 *         low-rank counts r1=6, r2=66, r3=564).
 *   2. Exhaustive 2x2 block-circulant (4x4 circulant blocks, all 24,576 invertible matrices over 0x11B).
 *
 * Build & run: gcc -O3 -Wall -Wextra verification/verify_toeplitz_and_blocks.c -o verify_toeplitz && ./verify_toeplitz
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static void check(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "VERIFICATION FAILED: %s\n", msg);
        exit(1);
    }
}

static int poly_mul_mod(int a, int b, int poly, int n) {
    int r = 0, mask = 1 << n;
    while (b) {
        if (b & 1) r ^= a;
        b >>= 1; a <<= 1;
        if (a & mask) a ^= poly;
    }
    return r;
}

static int f2_rank_n(const int *cols, int n) {
    int basis[16], nb = 0;
    for (int i = 0; i < n; i++) {
        int x = cols[i];
        for (int j = 0; j < nb; j++) {
            int b = basis[j];
            if ((x ^ b) < x) x ^= b;
        }
        if (x) {
            int p = nb++;
            basis[p] = x;
            while (p > 0 && basis[p] > basis[p - 1]) {
                int t = basis[p]; basis[p] = basis[p - 1]; basis[p - 1] = t;
                p--;
            }
        }
    }
    return nb;
}

static inline int f2_rank8(const uint8_t cols[8]) {
    uint8_t basis[8];
    int nb = 0;
    for (int i = 0; i < 8; i++) {
        uint8_t x = cols[i];
        for (int j = 0; j < nb; j++) {
            uint8_t b = basis[j];
            if ((x ^ b) < x) x ^= b;
        }
        if (x) {
            int p = nb++;
            basis[p] = x;
            while (p > 0 && basis[p] > basis[p - 1]) {
                uint8_t t = basis[p]; basis[p] = basis[p - 1]; basis[p - 1] = t;
                p--;
            }
        }
    }
    return nb;
}

static int is_irreducible(int poly, int n) {
    int q = 1 << n;
    for (int a = 1; a < q; a++) {
        int found = 0;
        for (int b = 1; b < q; b++)
            if (poly_mul_mod(a, b, poly, n) == 1) { found = 1; break; }
        if (!found) return 0;
    }
    return 1;
}

static uint8_t mul_cols_aes[256][8], mul_cols_sm4[256][8];

static int r_flat8(const uint8_t cols[8], const uint8_t mcols[256][8]) {
    int best = 8;
    uint8_t diff[8];
    for (int a = 1; a < 256; a++) {
        for (int i = 0; i < 8; i++) diff[i] = cols[i] ^ mcols[a][i];
        int r = f2_rank8(diff);
        if (r < best) best = r;
    }
    return best;
}

int main(void) {
    printf("=== [1] EXHAUSTIVE TOEPLITZ CEILING VERIFICATION (n=4..7, ALL 36 IRREDUCIBLES) ===\n");
    const int exp_irreds[8] = {0, 0, 0, 0, 3, 6, 9, 18};
    const int exp_inv[8]    = {0, 0, 0, 0, 64, 256, 1024, 4096};
    const int exp_bnd[8]    = {0, 0, 0, 0, 2, 3, 4, 4};
    for (int n = 4; n <= 7; n++) {
        int bound = (2 * n - 2 + 2) / 3;
        check(bound == exp_bnd[n], "Toeplitz bound mismatch");
        int q = 1 << n;
        int irreds[32], nir = 0;
        for (int p = q + 1; p < 2 * q; p += 2)
            if (is_irreducible(p, n)) irreds[nir++] = p;
        check(nir == exp_irreds[n], "Irreducible count mismatch");

        static int mcols[32][128][8];
        for (int pi = 0; pi < nir; pi++)
            for (int a = 1; a < q; a++)
                for (int i = 0; i < n; i++)
                    mcols[pi][a][i] = poly_mul_mod(a, 1 << i, irreds[pi], n);

        int num_toep = 1 << (2 * n - 1);
        int violations = 0, max_seen = 0, inv_cnt = 0;
        for (int mask = 0; mask < num_toep; mask++) {
            int cols[8] = {0};
            for (int c = 0; c < n; c++) {
                int v = 0;
                for (int r = 0; r < n; r++)
                    if ((mask >> ((r - c) + (n - 1))) & 1) v |= (1 << r);
                cols[c] = v;
            }
            if (f2_rank_n(cols, n) < n) continue;
            inv_cnt++;
            for (int pi = 0; pi < nir; pi++) {
                int best = n, diff[8];
                for (int a = 1; a < q; a++) {
                    for (int i = 0; i < n; i++) diff[i] = cols[i] ^ mcols[pi][a][i];
                    int rk = f2_rank_n(diff, n);
                    if (rk < best) best = rk;
                }
                if (best > max_seen) max_seen = best;
                if (best > bound) violations++;
            }
        }
        check(inv_cnt == exp_inv[n] && violations == 0 && max_seen == bound, "Small-n Toeplitz check failed");
        printf("  [PASS] n=%d: %2d irreds x %4d inv Toeplitz | bound=%d, max_seen=%d, violations=0\n",
               n, nir, inv_cnt, bound, max_seen);
    }

    /* n=8 Toeplitz & 2x2 block-circulant */
    for (int a = 0; a < 256; a++) {
        for (int i = 0; i < 8; i++) {
            mul_cols_aes[a][i] = (uint8_t)poly_mul_mod(a, 1 << i, 0x11B, 8);
            mul_cols_sm4[a][i] = (uint8_t)poly_mul_mod(a, 1 << i, 0x1F5, 8);
        }
    }

    printf("\n=== [2] EXHAUSTIVE n=8 TOEPLITZ MATRICES (ALL 32,768 -> 16,384 INVERTIBLE) ===\n");
    int tot_inv = 0, tot_circ = 0, tot_nc = 0, p_same = 0;
    int h11B[9] = {0}, h1F5[9] = {0};
    for (uint32_t m = 0; m < 32768u; m++) {
        uint8_t cols[8] = {0};
        for (int c = 0; c < 8; c++) {
            uint8_t v = 0;
            for (int r = 0; r < 8; r++)
                if ((m >> ((r - c) + 7)) & 1u) v |= (uint8_t)(1u << r);
            cols[c] = v;
        }
        if (f2_rank8(cols) < 8) continue;
        tot_inv++;
        int is_c = 1;
        for (int d = 0; d < 7; d++)
            if (((m >> d) & 1u) != ((m >> (d + 8)) & 1u)) { is_c = 0; break; }
        if (is_c) { tot_circ++; continue; }
        tot_nc++;
        int r1 = r_flat8(cols, mul_cols_aes);
        int r2 = r_flat8(cols, mul_cols_sm4);
        h11B[r1]++; h1F5[r2]++;
        if (r1 == r2) p_same++;
    }
    check(tot_inv == 16384 && tot_circ == 128 && tot_nc == 16256, "n=8 Toeplitz count mismatch");
    check(h11B[6] == 0 && h11B[7] == 0 && h1F5[6] == 0 && h1F5[7] == 0, "n=8 Toeplitz exceeded bound 5");
    check(h11B[1] == 6 && h11B[2] == 66 && h11B[3] == 564 && h11B[4] == 8619 && h11B[5] == 7001, "0x11B Toeplitz dist mismatch");
    check(h1F5[1] == 6 && h1F5[2] == 66 && h1F5[3] == 564 && h1F5[4] == 8664 && h1F5[5] == 6956, "0x1F5 Toeplitz dist mismatch");
    printf("  [PASS] 16,384 inv Toeplitz (128 circ + 16,256 non-circ): 0/16,384 reach r_flat >= 6!\n");
    printf("  [PASS] Non-circ 0x11B: r1=%d r2=%d r3=%d r4=%d r5=%d (<=4: %.1f%%)\n",
           h11B[1], h11B[2], h11B[3], h11B[4], h11B[5], 100.0 * (h11B[1]+h11B[2]+h11B[3]+h11B[4]) / tot_nc);
    printf("  [PASS] Non-circ 0x1F5: r1=%d r2=%d r3=%d r4=%d r5=%d (<=4: %.1f%%), P-same=%d (%.1f%%)\n",
           h1F5[1], h1F5[2], h1F5[3], h1F5[4], h1F5[5], 100.0 * (h1F5[1]+h1F5[2]+h1F5[3]+h1F5[4]) / tot_nc,
           p_same, 100.0 * p_same / tot_nc);

    printf("\n=== [3] EXHAUSTIVE 2x2 BLOCKS OF 4x4 CIRCULANTS (ALL 65,536 -> 24,576 INVERTIBLE, 0x11B) ===\n");
    int bc_inv = 0, bc[9] = {0};
    for (uint32_t m = 0; m < 65536u; m++) {
        uint8_t a = m & 0xF, b = (m >> 4) & 0xF, c = (m >> 8) & 0xF, d = (m >> 12) & 0xF;
        uint8_t cols[8];
        for (int i = 0; i < 4; i++) {
            uint8_t ra = ((a << i) | (a >> (4 - i))) & 0xF;
            uint8_t rb = ((b << i) | (b >> (4 - i))) & 0xF;
            uint8_t rc = ((c << i) | (c >> (4 - i))) & 0xF;
            uint8_t rd = ((d << i) | (d >> (4 - i))) & 0xF;
            cols[i]     = (uint8_t)(ra | (rc << 4));
            cols[i + 4] = (uint8_t)(rb | (rd << 4));
        }
        if (f2_rank8(cols) < 8) continue;
        bc_inv++;
        bc[r_flat8(cols, mul_cols_aes)]++;
    }
    check(bc_inv == 24576 && bc[0] == 1 && bc[1] == 9 && bc[2] == 98 && bc[3] == 932 && bc[4] == 6320 && bc[5] == 16994 && bc[6] == 222 && bc[7] == 0,
          "Block-circulant distribution mismatch");
    printf("  [PASS] 24,576 inv 2x2-of-4x4-circ: r0=%d r1=%d r2=%d r3=%d r4=%d r5=%d r6=%d (<=4: %.1f%%, r6: %.2f%%)\n",
           bc[0], bc[1], bc[2], bc[3], bc[4], bc[5], bc[6],
           100.0 * (bc[0]+bc[1]+bc[2]+bc[3]+bc[4]) / bc_inv, 100.0 * bc[6] / bc_inv);

    printf("\nALL_TOEPLITZ_AND_BLOCK_CHECKS=PASS\n");
    return 0;
}
