#!/usr/bin/env python3
"""
Unified Zero-Dependency Algebraic & Standardized S-Box Verifier
for "Exact PGL_2-Flat Foliations of Circulant and Toeplitz Affine Layers and
Zero-Key-Guess 3.0-Round Key Recovery in GF(2^n)-Inversion S-Boxes".

Runs cleanly under `python3 -B -W error -O` (uses explicit non-elidable checks,
never relying on `assert` statements).

Covers:
  [1] Separation Theorem (Thm. 1): 0/48 AES & 0/8 SM4 flat-leaf preimages are F2-affine.
  [2] Structural Properties (Prop. 2):
        - Duality invariance r_flat(M^-1)=r_flat(M), r_flat^Gamma(M^-1)=r_flat^Gamma(M)
        - Field-scaling & semilinear bi-invariance (representation independence)
        - Frobenius trap: r_flat(sigma)=7, r_flat^Gamma(sigma)=0
        - Rank-perturbation subadditivity
  [3] Exact Rank-Pade Equivalence, 66-Irreducible Sweep (n=4..8), 4^d Law, PGammaL_2 Dominance.
  [4] Complete Active Standardized GF(2^8)-Inversion S-Box Audit:
        AES / ARIA S1, SM4 (GB/T 32907 / ISO 18033-3 Amd 1), Camellia s1..s4 (RFC 3713),
        ARIA S2 (RFC 5794), CLEFIA S1 (RFC 6114 / ISO 29192-2, 256/256 verified),
        plus N=1,000 random GL_8(F_2) baseline & double-affine phase transition sweeps.
  [5] Minimal Non-Circulant Perturbation Boundary (J19-J22) & Sparse Optimal Matrix M*.
"""
import math
import random
import time
from collections import Counter
from itertools import combinations


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


class GF2m:
    def __init__(self, m: int, poly: int):
        self.m = m
        self.q = 1 << m
        self.poly = poly
        self.mul = [[0] * self.q for _ in range(self.q)]
        for a in range(self.q):
            for b in range(self.q):
                r, aa, bb = 0, a, b
                while bb:
                    if bb & 1:
                        r ^= aa
                    bb >>= 1
                    aa <<= 1
                    if aa & self.q:
                        aa ^= poly
                self.mul[a][b] = r
        self.inv = [0] * self.q
        for a in range(1, self.q):
            for b in range(1, self.q):
                if self.mul[a][b] == 1:
                    self.inv[a] = b
                    break
            if self.inv[a] == 0:
                raise ValueError("reducible polynomial")
        self.frob = [[x for x in range(self.q)]]
        for _ in range(m - 1):
            prev = self.frob[-1]
            self.frob.append([self.mul[v][v] for v in prev])

    def cr(self, a: int, b: int, c: int, d: int) -> int:
        return self.mul[self.mul[a ^ c][b ^ d]][self.inv[self.mul[a ^ d][b ^ c]]]


class GF256Composite:
    """Exact Camellia composite field GF((2^4)^2) [u^4+u+1=0x13, y^2+y+9]."""

    def __init__(self):
        m16 = [[0] * 16 for _ in range(16)]
        for a in range(16):
            for b in range(16):
                r, aa, bb = 0, a, b
                while bb:
                    if bb & 1:
                        r ^= aa
                    bb >>= 1
                    aa <<= 1
                    if aa & 16:
                        aa ^= 0x13
                m16[a][b] = r
        self.q = 256
        self.mul = [[0] * 256 for _ in range(256)]
        for x in range(256):
            a1, b1 = (x >> 4) & 0xF, x & 0xF
            for y in range(256):
                a2, b2 = (y >> 4) & 0xF, y & 0xF
                aa = m16[a1][a2]
                cy = aa ^ m16[a1][b2] ^ m16[b1][a2]
                c1 = m16[aa][9] ^ m16[b1][b2]
                self.mul[x][y] = (cy << 4) | c1
        self.inv = [0] * 256
        for x in range(1, 256):
            for y in range(1, 256):
                if self.mul[x][y] == 1:
                    self.inv[x] = y
                    break
        self.frob = [[x for x in range(256)]]
        for _ in range(7):
            prev = self.frob[-1]
            self.frob.append([self.mul[v][v] for v in prev])

    def cr(self, a: int, b: int, c: int, d: int) -> int:
        return self.mul[self.mul[a ^ c][b ^ d]][self.inv[self.mul[a ^ d][b ^ c]]]


def f2_rank(cols: list[int]) -> int:
    basis = []
    for v in cols:
        x = v
        for b in basis:
            if (x >> (b.bit_length() - 1)) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def apply_cols(cols: list[int], x: int) -> int:
    y = 0
    for i, c in enumerate(cols):
        if (x >> i) & 1:
            y ^= c
    return y


def comp_cols(A: list[int], B: list[int]) -> list[int]:
    return [apply_cols(A, b) for b in B]


def mat_inv(cols: list[int]) -> list[int]:
    n = len(cols)
    rows = [0] * n
    for r in range(n):
        for c in range(n):
            if (cols[c] >> r) & 1:
                rows[r] |= 1 << c
        rows[r] |= 1 << (r + n)
    for col in range(n):
        piv = next((r for r in range(col, n) if (rows[r] >> col) & 1), None)
        check(piv is not None, "Singular matrix in mat_inv")
        rows[col], rows[piv] = rows[piv], rows[col]
        for r in range(n):
            if r != col and ((rows[r] >> col) & 1):
                rows[r] ^= rows[col]
    inv_cols = [0] * n
    for r in range(n):
        inv_row = rows[r] >> n
        for c in range(n):
            if (inv_row >> c) & 1:
                inv_cols[c] |= 1 << r
    return inv_cols


def rol(v: int, r: int, n: int = 8) -> int:
    r %= n
    mask = (1 << n) - 1
    return ((v << r) | (v >> (n - r))) & mask


def circ_cols(c0: int, n: int = 8) -> list[int]:
    return [rol(c0, i, n) for i in range(n)]


def bitrev8(v: int) -> int:
    return sum(((v >> i) & 1) << (7 - i) for i in range(8))


def r_flat_full(gf, cols: list[int]):
    n = len(cols)
    r0 = n
    a0 = []
    for a in range(1, gf.q):
        r = f2_rank([cols[i] ^ gf.mul[a][1 << i] for i in range(n)])
        if r < r0:
            r0, a0 = r, [a]
        elif r == r0:
            a0.append(a)
    rg = r0
    pg = [(0, a) for a in a0]
    for k in range(1, n):
        fk = gf.frob[k]
        for a in range(1, gf.q):
            r = f2_rank([cols[i] ^ gf.mul[a][fk[1 << i]] for i in range(n)])
            if r < rg:
                rg, pg = r, [(k, a)]
            elif r == rg:
                pg.append((k, a))
    return r0, a0, rg, pg


def cosets_of_kernel(diff_cols: list[int]) -> list[list[int]]:
    ker = [y for y in range(256) if apply_cols(diff_cols, y) == 0]
    seen = set()
    res = []
    for v in range(256):
        if v not in seen:
            c = [v ^ k for k in ker]
            seen.update(c)
            res.append(c)
    return res


def is_affine_subspace(S: list[int]) -> bool:
    S_set = set(S)
    if not S_set:
        return False
    a0 = next(iter(S_set))
    shifted = {x ^ a0 for x in S_set}
    for x in shifted:
        for y in shifted:
            if (x ^ y) not in shifted:
                return False
    return True


def pade_deg(c0: int, n: int) -> int:
    for d in range(n // 2 + 1):
        cols = [1 << j for j in range(d + 1)] + [rol(c0, j, n) for j in range(d + 1)]
        if f2_rank(cols) < 2 * (d + 1):
            return d
    return n


def all_irreducibles(m: int) -> list[int]:
    res = []
    for p in range((1 << m) + 1, 1 << (m + 1), 2):
        try:
            GF2m(m, p)
            res.append(p)
        except ValueError:
            pass
    return res


def sbox_du_nl(S: list[int]) -> tuple[int, int]:
    # Exact differential uniformity and nonlinearity (Walsh-Hadamard)
    max_du = 0
    for dx in range(1, 256):
        cnt = [0] * 256
        for x in range(256):
            dy = S[x] ^ S[x ^ dx]
            cnt[dy] += 1
        mx = max(cnt)
        if mx > max_du:
            max_du = mx
    # Nonlinearity via FWHT for each nonzero output mask b
    max_walsh = 0
    for b in range(1, 256):
        arr = [1 if (bin(b & S[x]).count("1") & 1) == 0 else -1 for x in range(256)]
        h = 1
        while h < 256:
            for i in range(0, 256, h * 2):
                for j in range(i, i + h):
                    u, v = arr[j], arr[j + h]
                    arr[j] = u + v
                    arr[j + h] = u - v
            h *= 2
        mw = max(abs(v) for v in arr)
        if mw > max_walsh:
            max_walsh = mw
    nl = 128 - max_walsh // 2
    return max_du, nl


def max_2r_gc(gf: GF2m, cols: list[int]) -> tuple[int, int, int]:
    res = []
    for cmc in (1, 2, 3):
        cnt = {}
        for u in range(1, 256):
            lu = apply_cols(cols, u)
            g = apply_cols(cols, gf.inv[gf.mul[cmc][lu]])
            mu = gf.mul[u][g]
            cnt[mu] = cnt.get(mu, 0) + 1
        res.append(max(cnt.values()))
    return tuple(res)


# Full official RFC 6114 Table 2: CLEFIA S-Box S1 (256 bytes)
CLEFIA_S1_OFFICIAL = [
    0x6c,0xda,0xc3,0xe9,0x4e,0x9d,0x0a,0x3d,0xb8,0x36,0xb4,0x38,0x13,0x34,0x0c,0xd9,
    0xbf,0x74,0x94,0x8f,0xb7,0x9c,0xe5,0xdc,0x9e,0x07,0x49,0x4f,0x98,0x2c,0xb0,0x93,
    0x12,0xeb,0xcd,0xb3,0x92,0xe7,0x41,0x60,0xe3,0x21,0x27,0x3b,0xe6,0x19,0xd2,0x0e,
    0x91,0x11,0xc7,0x3f,0x2a,0x8e,0xa1,0xbc,0x2b,0xc8,0xc5,0x0f,0x5b,0xf3,0x87,0x8b,
    0xfb,0xf5,0xde,0x20,0xc6,0xa7,0x84,0xce,0xd8,0x65,0x51,0xc9,0xa4,0xef,0x43,0x53,
    0x25,0x5d,0x9b,0x31,0xe8,0x3e,0x0d,0xd7,0x80,0xff,0x69,0x8a,0xba,0x0b,0x73,0x5c,
    0x6e,0x54,0x15,0x62,0xf6,0x35,0x30,0x52,0xa3,0x16,0xd3,0x28,0x32,0xfa,0xaa,0x5e,
    0xcf,0xea,0xed,0x78,0x33,0x58,0x09,0x7b,0x63,0xc0,0xc1,0x46,0x1e,0xdf,0xa9,0x99,
    0x55,0x04,0xc4,0x86,0x39,0x77,0x82,0xec,0x40,0x18,0x90,0x97,0x59,0xdd,0x83,0x1f,
    0x9a,0x37,0x06,0x24,0x64,0x7c,0xa5,0x56,0x48,0x08,0x85,0xd0,0x61,0x26,0xca,0x6f,
    0x7e,0x6a,0xb6,0x71,0xa0,0x70,0x05,0xd1,0x45,0x8c,0x23,0x1c,0xf0,0xee,0x89,0xad,
    0x7a,0x4b,0xc2,0x2f,0xdb,0x5a,0x4d,0x76,0x67,0x17,0x2d,0xf4,0xcb,0xb1,0x4a,0xa8,
    0xb5,0x22,0x47,0x3a,0xd5,0x10,0x4c,0x72,0xcc,0x00,0xf9,0xe0,0xfd,0xe2,0xfe,0xae,
    0xf8,0x5f,0xab,0xf1,0x1b,0x42,0x81,0xd6,0xbe,0x44,0x29,0xa6,0x57,0xb9,0xaf,0xf2,
    0xd4,0x75,0x66,0xbb,0x68,0x9f,0x50,0x02,0x01,0x3c,0x7f,0x8d,0x1a,0x88,0xbd,0xac,
    0xf7,0xe4,0x79,0x96,0xa2,0xfc,0x6d,0xb2,0x6b,0x03,0xe1,0x2e,0x7d,0x14,0x95,0x1d,
]


def main() -> None:
    t0 = time.perf_counter()
    gf_aes = GF2m(8, 0x11B)
    gf_sm4 = GF2m(8, 0x1F5)
    gf_clef = GF2m(8, 0x11D)
    gf_cam = GF256Composite()

    aes_cols = circ_cols(0x1F)
    sm4_cols = circ_cols(0xCB)
    sm4_inv_cols = circ_cols(0x85)
    aria_B_cols = [0xAC, 0xC5, 0x12, 0xCF, 0x5B, 0x5F, 0x85, 0xEE]
    cam_f_cols = [0x32, 0x48, 0x81, 0x24, 0x09, 0x30, 0x84, 0x42]
    cam_h_cols = [0x14, 0x28, 0xC1, 0x82, 0x20, 0x09, 0xD0, 0x06]
    clef_f_cols = [0x69, 0x10, 0x1C, 0x84, 0xC4, 0x0A, 0x4E, 0x01]
    clef_g_cols = [0x40, 0x84, 0x01, 0xA0, 0x2A, 0x18, 0x61, 0x02]
    mstar_cols = [0x50, 0x0C, 0x81, 0x02, 0x04, 0xA0, 0xC2, 0x31]

    # =========================================================================
    # [1] Separation Theorem: Non-Affinity of Flat-Leaf Preimages
    # =========================================================================
    print("=== [1] SEPARATION THEOREM: FLAT-LEAF PREIMAGE NON-AFFINITY ===")
    aes_tot, aes_aff = 0, 0
    for alpha in (0x1F, 0x5F, 0xAE):
        diff = [aes_cols[i] ^ gf_aes.mul[alpha][1 << i] for i in range(8)]
        check(f2_rank(diff) == 4, f"AES rank != 4 at {hex(alpha)}")
        for coset in cosets_of_kernel(diff):
            check(len(coset) == 16, "AES coset size != 16")
            aes_tot += 1
            if is_affine_subspace([gf_aes.inv[y] for y in coset]):
                aes_aff += 1
    check(aes_tot == 48 and aes_aff == 0, f"AES affine preimages {aes_aff}/{aes_tot}")
    print(f"  [PASS] AES flat-leaf preimages that are F2-affine subspaces: {aes_aff}/{aes_tot}")

    sm4_diff = [sm4_cols[i] ^ gf_sm4.mul[0x35][1 << i] for i in range(8)]
    check(f2_rank(sm4_diff) == 3, "SM4 rank != 3 at 0x35")
    sm4_tot, sm4_aff = 0, 0
    for coset in cosets_of_kernel(sm4_diff):
        check(len(coset) == 32, "SM4 coset size != 32")
        sm4_tot += 1
        if is_affine_subspace([gf_sm4.inv[y] for y in coset]):
            sm4_aff += 1
    check(sm4_tot == 8 and sm4_aff == 0, f"SM4 affine preimages {sm4_aff}/{sm4_tot}")
    print(f"  [PASS] SM4 outer flat-leaf preimages that are F2-affine subspaces: {sm4_aff}/{sm4_tot}")

    # =========================================================================
    # [2] Structural Properties: Duality, Bi-Invariance, Frobenius Trap
    # =========================================================================
    print("\n=== [2] STRUCTURAL PROPERTIES: DUALITY, BI-INVARIANCE & FROBENIUS TRAP ===")
    frob1_cols = [gf_aes.frob[1][1 << i] for i in range(8)]
    rf_sig, _, rfg_sig, _ = r_flat_full(gf_aes, frob1_cols)
    check((rf_sig, rfg_sig) == (7, 0), f"Frobenius trap mismatch: {(rf_sig, rfg_sig)}")
    print(f"  [PASS] Frobenius trap sigma(x)=x^2: r_flat={rf_sig}, r_flat^Gamma={rfg_sig}")

    rng = random.Random(2026)
    test_mats = [("AES", gf_aes, aes_cols), ("SM4", gf_sm4, sm4_cols),
                 ("M*", gf_aes, mstar_cols), ("CLEFIA_f", gf_clef, clef_f_cols),
                 ("CLEFIA_g", gf_clef, clef_g_cols)]
    while len(test_mats) < 55:
        M = [rng.randrange(256) for _ in range(8)]
        if f2_rank(M) == 8:
            test_mats.append((f"rand{len(test_mats)}", gf_aes, M))
    for name, gf, M in test_mats:
        r1, _, rg1, _ = r_flat_full(gf, M)
        r2, _, rg2, _ = r_flat_full(gf, mat_inv(M))
        check((r1, rg1) == (r2, rg2), f"Duality failed on {name}")
    print(f"  [PASS] Duality invariance r_flat(M^-1)=r_flat(M), r_flat^Gamma(M^-1)=r_flat^Gamma(M): {len(test_mats)}/{len(test_mats)}")

    # Bi-invariance under F_{2^8}* scaling & Frobenius (Proposition 2 extension)
    for name, gf, M in [("AES", gf_aes, aes_cols), ("M*", gf_aes, mstar_cols), ("CLEFIA_g", gf_clef, clef_g_cols)]:
        r0, _, rg0, _ = r_flat_full(gf, M)
        for beta, gamma, ka, kb in [(0x03, 0x57, 1, 2), (0xA9, 0x1D, 3, 5)]:
            mb = [gf.mul[beta][1 << i] for i in range(8)]
            mg = [gf.mul[gamma][1 << i] for i in range(8)]
            fa = [gf.frob[ka][1 << i] for i in range(8)]
            fb = [gf.frob[kb][1 << i] for i in range(8)]
            # Pure scaling preserves both r_flat and r_flat^Gamma
            Ms = comp_cols(mb, comp_cols(M, mg))
            rs, _, rgs, _ = r_flat_full(gf, Ms)
            check((rs, rgs) == (r0, rg0), f"Scaling bi-invariance failed on {name}")
            # Semilinear scaling preserves r_flat^Gamma
            Msemi = comp_cols(fa, comp_cols(Ms, fb))
            _, _, rgsemi, _ = r_flat_full(gf, Msemi)
            check(rgsemi == rg0, f"Semilinear bi-invariance failed on {name}")
    print("  [PASS] Field-scaling (r_flat, r_flat^Gamma) & semilinear (r_flat^Gamma) bi-invariance verified")

    # =========================================================================
    # [3] Rank-Pade Equivalence across ALL 66 Irreducibles (n=4..8), 4^d Law, PGammaL_2
    # =========================================================================
    print("\n=== [3] RANK-PADE EQUIVALENCE (ALL 66 IRREDUCIBLES n=4..8), 4^d LAW & PGammaL_2 ===")
    total_irreds = 0
    for n in (4, 5, 6, 7, 8):
        irreds = all_irreducibles(n)
        total_irreds += len(irreds)
        inv_circs = [c0 for c0 in range(1, 1 << n) if f2_rank(circ_cols(c0, n)) == n]
        pdegs = {c0: pade_deg(c0, n) for c0 in inv_circs}
        for p in irreds:
            gf = GF2m(n, p)
            for c0 in inv_circs:
                cols = circ_cols(c0, n)
                rf = min(f2_rank([cols[i] ^ gf.mul[a][1 << i] for i in range(n)]) for a in range(1, gf.q))
                check(rf == pdegs[c0], f"Mismatch n={n} p={hex(p)} c0={hex(c0)}: {rf} != {pdegs[c0]}")
        dist = dict(sorted(Counter(pdegs.values()).items()))
        if n == 4:
            check(dist == {0: 1, 1: 3, 2: 4}, f"n=4 dist {dist}")
        if n == 8:
            check(dist == {0: 1, 1: 3, 2: 12, 3: 48, 4: 64}, f"n=8 dist {dist}")
        print(f"  [PASS] n={n}: {len(irreds):2d} irreducibles x {len(inv_circs):3d} circulants = {len(irreds)*len(inv_circs):4d} pairs, 0 mismatches, dist={dist}")
    check(total_irreds == 66, f"Expected 66 irreducibles, got {total_irreds}")

    # PGammaL_2 dominance over all 128 circulants in 0x11B and 0x1F5
    inv_circs_8 = [c0 for c0 in range(256) if f2_rank(circ_cols(c0, 8)) == 8]
    for lbl, gf in [("0x11B", gf_aes), ("0x1F5", gf_sm4)]:
        drops = 0
        for c0 in inv_circs_8:
            r0, _, rg, _ = r_flat_full(gf, circ_cols(c0, 8))
            if rg < r0:
                drops += 1
        check(drops == 0, f"PGammaL_2 drop on {lbl}: {drops}")
        print(f"  [PASS] PGammaL_2 Frobenius dominance over {lbl}: 0/128 circulants improve at k=1..7")

    # =========================================================================
    # [4] Standardized Modern GF(2^8)-Inversion S-Boxes & Double-Affine Sweeps
    # =========================================================================
    print("\n=== [4] STANDARDIZED MODERN GF(2^8)-INVERSION S-BOXES & DOUBLE-AFFINE SWEEPS ===")
    # AES
    aes_sbox = [apply_cols(aes_cols, gf_aes.inv[x]) ^ 0x63 for x in range(256)]
    check(aes_sbox[:4] == [0x63, 0x7C, 0x77, 0x7B] and aes_sbox[0x53] == 0xED and aes_sbox[0xFF] == 0x16, "AES test vectors")
    r_aes, a_aes, rg_aes, _ = r_flat_full(gf_aes, aes_cols)
    check(r_aes == 4 and rg_aes == 4 and set(a_aes) == {0x1F, 0x5F, 0xAE}, "AES r_flat")
    print(f"  [PASS] AES (0x11B, 0x1F): r_flat={r_aes}, r_flat^Gamma={rg_aes}, alphas={[hex(a) for a in a_aes]}, off-pole CR={3*(15*math.comb(16,4)+math.comb(15,4))}")

    # SM4
    check(bitrev8(0xCB) == 0xD3, "SM4 bitrev(0xCB) != 0xD3")
    check(all(apply_cols(sm4_inv_cols, apply_cols(sm4_cols, x)) == x for x in range(256)), "SM4 inv")
    sm4_sbox = [apply_cols(sm4_cols, gf_sm4.inv[apply_cols(sm4_cols, x) ^ 0xD3]) ^ 0xD3 for x in range(256)]
    check(sm4_sbox[:8] == [0xD6, 0x90, 0xE9, 0xFE, 0xCC, 0xE1, 0x3D, 0xB7], "SM4 test vectors")
    diff_sm4_inv = [sm4_inv_cols[i] ^ gf_sm4.mul[0xFF][1 << i] for i in range(8)]
    check(diff_sm4_inv == [0x7A, 0, 0, 0, 0, 0, 0xF4, 0x1D], f"SM4 5-zero-col mismatch: {diff_sm4_inv}")
    r_sm4, a_sm4, rg_sm4, _ = r_flat_full(gf_sm4, sm4_cols)
    check(r_sm4 == 3 and rg_sm4 == 3 and a_sm4 == [0x35], "SM4 r_flat")
    # SM4 full double-affine flat intersection blocks & CR preservation
    c1_sm4 = cosets_of_kernel([sm4_cols[i] ^ gf_sm4.mul[0x35][1 << i] for i in range(8)])
    c2_sm4 = cosets_of_kernel([sm4_cols[i] ^ gf_sm4.mul[0x35][1 << i] for i in range(8)])
    sm4_blks = []
    for ci in c1_sm4:
        pts_by_co = {}
        for x in ci:
            u = apply_cols(sm4_cols, x) ^ 0xD3
            if u == 0:
                continue
            y = gf_sm4.inv[u]
            for idx_o, co in enumerate(c2_sm4):
                if y in co:
                    pts_by_co.setdefault(idx_o, []).append(x)
                    break
        for pts in pts_by_co.values():
            if len(pts) >= 4:
                sm4_blks.append(pts)
    sm4_mx_blk = max(len(b) for b in sm4_blks)
    sm4_cr_tot = sum(math.comb(len(b), 4) for b in sm4_blks)
    check(len(sm4_blks) == 37 and sm4_mx_blk == 8 and sm4_cr_tot == 413,
          f"SM4 full blocks mismatch: {len(sm4_blks)}, max={sm4_mx_blk}, cr={sm4_cr_tot}")
    for b in sm4_blks:
        for i1 in range(len(b)):
            for i2 in range(i1 + 1, len(b)):
                for i3 in range(i2 + 1, len(b)):
                    for i4 in range(i3 + 1, len(b)):
                        xs = (b[i1], b[i2], b[i3], b[i4])
                        ys = tuple(sm4_sbox[x] for x in xs)
                        check(gf_sm4.cr(*xs) == gf_sm4.cr(*ys), "SM4 full block CR mismatch")
    print(f"  [PASS] SM4 (0x1F5, LSB 0xCB = rev(0xD3)): r_flat={r_sm4}, r_flat^Gamma={rg_sm4}, 5 zero cols, outer CR={7*math.comb(32,4)+math.comb(31,4)}, full {len(sm4_blks)} blks (max {sm4_mx_blk}, {sm4_cr_tot}/{sm4_cr_tot} CR)")

    # Camellia s1..s4
    cam_s1 = [apply_cols(cam_h_cols, gf_cam.inv[apply_cols(cam_f_cols, x ^ 0xC5)]) ^ 0x6E for x in range(256)]
    check(cam_s1[:8] == [0x70, 0x82, 0x2C, 0xEC, 0xB3, 0x27, 0xC0, 0xE5], "Camellia s1 test vectors")
    r_cf, a_cf, rg_cf, pg_cf = r_flat_full(gf_cam, cam_f_cols)
    r_ch, a_ch, rg_ch, pg_ch = r_flat_full(gf_cam, cam_h_cols)
    check((r_cf, rg_cf, r_ch, rg_ch) == (5, 5, 6, 4), "Camellia s1 ranks")
    # Camellia s1 PGL_2 (0 blocks >= 4) & PGammaL_2 (check all optimal pairs in pg_cf x pg_ch)
    cam_pgl_ge4 = 0
    for af in a_cf:
        c1 = cosets_of_kernel([cam_f_cols[i] ^ gf_cam.mul[af][1 << i] for i in range(8)])
        for ah in a_ch:
            c2 = cosets_of_kernel([cam_h_cols[i] ^ gf_cam.mul[ah][1 << i] for i in range(8)])
            for ci in c1:
                imgs = {gf_cam.inv[apply_cols(cam_f_cols, x ^ 0xC5)] for x in ci if apply_cols(cam_f_cols, x ^ 0xC5) != 0}
                for co in c2:
                    if len(imgs.intersection(co)) >= 4:
                        cam_pgl_ge4 += 1
    check(cam_pgl_ge4 == 0, f"Camellia s1 PGL_2 blocks>=4: {cam_pgl_ge4}")
    check((2, 0xC3) in pg_ch, f"Camellia h PGammaL_2 missing (2, 0xC3): {pg_ch}")
    cam_g_all = []
    for kf, af in pg_cf:
        c1_cam = cosets_of_kernel([cam_f_cols[i] ^ gf_cam.mul[af][gf_cam.frob[kf][1 << i]] for i in range(8)])
        for kh, ah in pg_ch:
            c2_cam_g = cosets_of_kernel([cam_h_cols[i] ^ gf_cam.mul[ah][gf_cam.frob[kh][1 << i]] for i in range(8)])
            blks = []
            for ci in c1_cam:
                pts_by_co = {}
                for x in ci:
                    u = apply_cols(cam_f_cols, x ^ 0xC5)
                    if u == 0:
                        continue
                    y = gf_cam.inv[u]
                    for idx_o, co in enumerate(c2_cam_g):
                        if y in co:
                            pts_by_co.setdefault(idx_o, []).append(x)
                            break
                for pts in pts_by_co.values():
                    if len(pts) >= 4:
                        blks.append(pts)
            if blks:
                cam_g_all.append(((kf, af), (kh, ah), blks))
    cam_g_blks = [b for _, _, bs in cam_g_all for b in bs]
    cam_g_mx = max((len(b) for b in cam_g_blks), default=0)
    cam_g_cr = sum(math.comb(len(b), 4) for b in cam_g_blks)
    check(len(cam_g_blks) == 3 and cam_g_mx == 5 and cam_g_cr == 7,
          f"Camellia s1 PGammaL_2 mismatch: {len(cam_g_blks)}, max={cam_g_mx}, cr={cam_g_cr}")
    for (kf, _), (kh, _), bs in cam_g_all:
        ktot = (kf + kh) % 8
        for b in bs:
            for i1 in range(len(b)):
                for i2 in range(i1 + 1, len(b)):
                    for i3 in range(i2 + 1, len(b)):
                        for i4 in range(i3 + 1, len(b)):
                            xs = (b[i1], b[i2], b[i3], b[i4])
                            ys = tuple(cam_s1[x] for x in xs)
                            check(gf_cam.frob[ktot][gf_cam.cr(*xs)] == gf_cam.cr(*ys), "Camellia s1 PGammaL_2 CR mismatch")
    # Camellia s2, s3, s4 1-bit rotated layers (RFC 3713: rol1/ror1 on output for s2/s3, rol1 on input for s4)
    rol1 = [((1 << i) << 1 | (1 << i) >> 7) & 0xFF for i in range(8)]
    ror1 = [((1 << i) >> 1 | (1 << i) << 7) & 0xFF for i in range(8)]
    r_s2, _, rg_s2, _ = r_flat_full(gf_cam, comp_cols(rol1, cam_h_cols))
    r_s3, _, rg_s3, _ = r_flat_full(gf_cam, comp_cols(ror1, cam_h_cols))
    r_s4, _, rg_s4, _ = r_flat_full(gf_cam, comp_cols(cam_f_cols, rol1))
    check((r_s2, rg_s2, r_s3, rg_s3, r_s4, rg_s4) == (5, 5, 5, 5, 5, 5),
          f"Camellia s2-s4 ranks: {(r_s2, rg_s2, r_s3, rg_s3, r_s4, rg_s4)}")
    print(f"  [PASS] Camellia s1..s4 (GF((2^4)^2)): f=({r_cf},{rg_cf}), h=({r_ch},{rg_ch}), PGL_2 blks=0, PGammaL_2 {len(cam_g_blks)} blks (max {cam_g_mx}, {cam_g_cr}/{cam_g_cr} CR), s2/s3/s4 rotated=(5,5)")

    # ARIA S2
    aria_s2 = [apply_cols(aria_B_cols, gf_aes.frob[3][gf_aes.inv[x]]) ^ 0xE2 for x in range(256)]
    check(aria_s2[:4] == [0xE2, 0x4E, 0x54, 0xFC], "ARIA S2 test vectors")
    r_ab, _, rg_ab, _ = r_flat_full(gf_aes, aria_B_cols)
    aria_bf3 = comp_cols(aria_B_cols, [gf_aes.frob[3][1 << i] for i in range(8)])
    r_abf3, a_abf3, rg_abf3, _ = r_flat_full(gf_aes, aria_bf3)
    check((r_ab, rg_ab, r_abf3, rg_abf3) == (6, 5, 5, 5) and a_abf3 == [0xFF], "ARIA S2 ranks")
    print(f"  [PASS] ARIA S2 (0x11B): B=({r_ab},{rg_ab}), B o sigma^3=({r_abf3},{rg_abf3}, alpha=0xFF)")

    # CLEFIA S1 (RFC 6114 / ISO/IEC 29192-2, 256/256 bit-for-bit verified!)
    clef_s1 = [apply_cols(clef_g_cols, gf_clef.inv[apply_cols(clef_f_cols, x) ^ 0x1E]) ^ 0x69 for x in range(256)]
    check(clef_s1 == CLEFIA_S1_OFFICIAL, "CLEFIA S1 256/256 mismatch vs RFC 6114 Table 2")
    r_clf, a_clf, rg_clf, pg_clf = r_flat_full(gf_clef, clef_f_cols)
    r_clg, a_clg, rg_clg, pg_clg = r_flat_full(gf_clef, clef_g_cols)
    check((r_clf, rg_clf, r_clg, rg_clg) == (5, 5, 5, 5), "CLEFIA S1 ranks")
    # Check PGL_2 optimal double-affine intersections
    mx_pgl, blks_pgl = 0, 0
    for af in a_clf:
        c1 = cosets_of_kernel([clef_f_cols[i] ^ gf_clef.mul[af][1 << i] for i in range(8)])
        for ag in a_clg:
            c2 = cosets_of_kernel([clef_g_cols[i] ^ gf_clef.mul[ag][1 << i] for i in range(8)])
            for ci in c1:
                imgs = {gf_clef.inv[apply_cols(clef_f_cols, x) ^ 0x1E] for x in ci if (apply_cols(clef_f_cols, x) ^ 0x1E) != 0}
                for co in c2:
                    sz = len(imgs.intersection(co))
                    if sz > mx_pgl:
                        mx_pgl = sz
                    if sz >= 4:
                        blks_pgl += 1
    check(mx_pgl == 3 and blks_pgl == 0, f"CLEFIA S1 PGL_2 blocks: max={mx_pgl}, blks>=4={blks_pgl}")
    # Check PGammaL_2 optimal double-affine intersections (all optimal (kf,af) x (kg,ag) pairs)
    clef_g_pairs = len(pg_clf) * len(pg_clg)
    mx_pg, blks_pg = 0, 0
    for kf, af in pg_clf:
        c1 = cosets_of_kernel([clef_f_cols[i] ^ gf_clef.mul[af][gf_clef.frob[kf][1 << i]] for i in range(8)])
        for kg, ag in pg_clg:
            c2 = cosets_of_kernel([clef_g_cols[i] ^ gf_clef.mul[ag][gf_clef.frob[kg][1 << i]] for i in range(8)])
            for ci in c1:
                imgs = {gf_clef.inv[apply_cols(clef_f_cols, x) ^ 0x1E] for x in ci if (apply_cols(clef_f_cols, x) ^ 0x1E) != 0}
                for co in c2:
                    sz = len(imgs.intersection(co))
                    if sz > mx_pg:
                        mx_pg = sz
                    if sz >= 4:
                        blks_pg += 1
    check(clef_g_pairs == 140 and mx_pg == 4 and blks_pg == 3,
          f"CLEFIA S1 PGammaL_2 mismatch: pairs={clef_g_pairs}, max={mx_pg}, blks>=4={blks_pg}")
    print(f"  [PASS] CLEFIA S1 (RFC 6114, 0x11D, 256/256): M_f=({r_clf},{rg_clf}, 12 XORs), M_g=({r_clg},{rg_clg}, 7 XORs), PGL_2 blks>=4={blks_pgl} (max {mx_pgl}), PGammaL_2 {clef_g_pairs} pairs -> {blks_pg} blks (max {mx_pg})")

    # Seeded N=1,000 Random GL_8(F_2) Baseline (Table 1)
    rng_gl = random.Random(20261212)
    frob_mul_tbl = [
        [[gf_aes.mul[a][gf_aes.frob[k][1 << i]] for i in range(8)] for a in range(1, 256)]
        for k in range(8)
    ]
    cnt_rf = Counter()
    cnt_rfg = Counter()
    for _ in range(1000):
        while True:
            cols = [rng_gl.randrange(256) for _ in range(8)]
            if f2_rank(cols) == 8:
                break
        mr = 8
        for ma in frob_mul_tbl[0]:
            rk = f2_rank([cols[i] ^ ma[i] for i in range(8)])
            if rk < mr:
                mr = rk
        mrg = mr
        for k in range(1, 8):
            for ma in frob_mul_tbl[k]:
                rk = f2_rank([cols[i] ^ ma[i] for i in range(8)])
                if rk < mrg:
                    mrg = rk
        cnt_rf[mr] += 1
        cnt_rfg[mrg] += 1
    check(cnt_rf == {4: 11, 5: 762, 6: 227} and cnt_rfg == {4: 84, 5: 916},
          f"Random GL_8(F_2) baseline mismatch: {dict(cnt_rf)}, {dict(cnt_rfg)}")
    print(f"  [PASS] Random GL_8(F_2) (N=1,000, seed=20261212): r_flat={dict(sorted(cnt_rf.items()))}, r_flat^Gamma={dict(sorted(cnt_rfg.items()))}")

    # Seeded Double-Affine Random Subspace Sweeps: (5,5), (4,4), (4,3) [20 pairs each] + (3,3) [500] + (2,2) [2000]
    rng_da_hi = random.Random(20261212)

    def rand_sub_dim(rng_obj, dim):
        while True:
            basis = [rng_obj.randrange(1, 256) for _ in range(dim)]
            sub = [0]
            for b in basis:
                sub = sub + [x ^ b for x in sub]
            if len(set(sub)) == (1 << dim):
                return sub

    def all_cosets_sub(sub):
        seen = [False] * 256
        cs = []
        for v in range(256):
            if not seen[v]:
                c = [v ^ s for s in sub]
                for x in c:
                    seen[x] = True
                cs.append(c)
        return cs

    expected_da_hi = {
        (5, 5): (171, 10, 767),
        (4, 4): (82, 5, 58),
        (4, 3): (65, 4, 7),
    }
    for d1, d2 in [(5, 5), (4, 4), (4, 3)]:
        mxs, ge4_cnts = [], []
        for _ in range(20):
            C1 = all_cosets_sub(rand_sub_dim(rng_da_hi, d1))
            C2 = all_cosets_sub(rand_sub_dim(rng_da_hi, d2))
            c2_id = [0] * 256
            for idx, c in enumerate(C2):
                for y in c:
                    c2_id[y] = idx
            cnt = {}
            for i1, c in enumerate(C1):
                for x in c:
                    k = (i1, c2_id[gf_aes.inv[x]])
                    cnt[k] = cnt.get(k, 0) + 1
            mxs.append(max(cnt.values()))
            ge4_cnts.append(sum(1 for v in cnt.values() if v >= 4))
        check((sum(mxs), max(mxs), sum(ge4_cnts)) == expected_da_hi[(d1, d2)],
              f"Double-affine ({d1},{d2}) mismatch: {(sum(mxs), max(mxs), sum(ge4_cnts))}")
        print(f"  [PASS] Double-affine ({d1},{d2}) 20 pairs (seed=20261212): mean_max={sum(mxs)/20:.2f} (overall_max={max(mxs)}), mean_blks>=4={sum(ge4_cnts)/20:.2f}")

    rng_da = random.Random(20261207)

    def rand_sub_3():
        while True:
            b = [rng_da.randrange(1, 256) for _ in range(3)]
            s = {0, b[0], b[1], b[2], b[0]^b[1], b[0]^b[2], b[1]^b[2], b[0]^b[1]^b[2]}
            if len(s) == 8:
                return list(s)

    def rand_sub_2():
        while True:
            a, b = rng_da.randrange(1, 256), rng_da.randrange(1, 256)
            if a != b:
                return [0, a, b, a ^ b]

    ge4_33, max_33 = 0, 0
    for _ in range(500):
        C1, C2 = all_cosets_sub(rand_sub_3()), all_cosets_sub(rand_sub_3())
        c2_id = [0] * 256
        for idx, c in enumerate(C2):
            for y in c:
                c2_id[y] = idx
        cnt = {}
        for i1, c in enumerate(C1):
            for x in c:
                k = (i1, c2_id[gf_aes.inv[x]])
                cnt[k] = cnt.get(k, 0) + 1
        mx = max(cnt.values())
        max_33 = max(max_33, mx)
        if mx >= 4:
            ge4_33 += 1
    check(ge4_33 == 21 and max_33 == 5, f"(3,3) sweep mismatch: {ge4_33}/500 max={max_33}")

    ge4_22, max_22 = 0, 0
    for _ in range(2000):
        C1, C2 = all_cosets_sub(rand_sub_2()), all_cosets_sub(rand_sub_2())
        c2_id = [0] * 256
        for idx, c in enumerate(C2):
            for y in c:
                c2_id[y] = idx
        cnt = {}
        for i1, c in enumerate(C1):
            for x in c:
                k = (i1, c2_id[gf_aes.inv[x]])
                cnt[k] = cnt.get(k, 0) + 1
        mx = max(cnt.values())
        max_22 = max(max_22, mx)
        if mx >= 4:
            ge4_22 += 1
    check(ge4_22 == 0 and max_22 == 3, f"(2,2) sweep mismatch: {ge4_22}/2000 max={max_22}")
    print(f"  [PASS] Double-affine sweeps: (3,3)={ge4_33}/500 ({100*ge4_33/500:.2f}%, max {max_33}); (2,2)={ge4_22}/2000 (max {max_22})")

    # =========================================================================
    # [5] Minimal Non-Circulant Perturbation Boundary (J19-J22) & Sparse M*
    # =========================================================================
    print("\n=== [5] MINIMAL NON-CIRCULANT PERTURBATION BOUNDARY (J19-J22) & SPARSE M* ===")

    def apply_flips(cols, fl):
        c = list(cols)
        for j, b in fl:
            c[j] ^= 1 << b
        return c

    # J19: Exhaustive 1-bit & 2-bit ceiling
    aes_d = [[aes_cols[i] ^ gf_aes.mul[a][1 << i] for i in range(8)] for a in (0x1F, 0x5F, 0xAE)]
    sm4_d = [sm4_cols[i] ^ gf_sm4.mul[0x35][1 << i] for i in range(8)]
    for p1 in range(64):
        for p2 in range(p1 + 1, 64):
            fl = [(p1 // 8, p1 % 8), (p2 // 8, p2 % 8)]
            check(min(f2_rank(apply_flips(d, fl)) for d in aes_d) <= 5, f"AES 2-bit exceeded 5 at {fl}")
            check(f2_rank(apply_flips(sm4_d, fl)) <= 5, f"SM4 2-bit exceeded 5 at {fl}")
    print("  [PASS] J19: 0/2,016 2-bit perturbations of AES or SM4 reach r_flat >= 6")

    # J20 + J22: 3-bit single-affine witnesses
    aes3 = apply_flips(aes_cols, [(0, 1), (3, 4), (5, 6)])
    sm43 = apply_flips(sm4_cols, [(0, 0), (2, 6), (3, 5)])
    r_a3, _, rg_a3, _ = r_flat_full(gf_aes, aes3)
    r_s3, _, rg_s3, _ = r_flat_full(gf_sm4, sm43)
    gc_a3 = max_2r_gc(gf_aes, aes3)
    gc_s3 = max_2r_gc(gf_sm4, sm43)
    check((r_a3, rg_a3, gc_a3) == (6, 5, (5, 5, 5)), f"AES 3-bit mismatch: {(r_a3, rg_a3, gc_a3)}")
    check((r_s3, rg_s3, gc_s3) == (6, 5, (4, 6, 5)), f"SM4 3-bit mismatch: {(r_s3, rg_s3, gc_s3)}")
    aes3_inv = mat_inv(aes3)
    check(sum(bin(c).count("1") for c in aes3) - 8 == 29 and sum(bin(c).count("1") for c in aes3_inv) - 8 == 22, "AES-3bit XORs")
    s_a3 = [apply_cols(aes3, gf_aes.inv[x]) ^ 0x63 for x in range(256)]
    check(sum(1 for x in range(256) if s_a3[x] == x) == 0 and sum(1 for x in range(256) if s_a3[x] == (x ^ 0xFF)) == 2, "AES-3bit FP/OFP")
    a3_lams = [0x00, 0xFA, 0x47, 0x19, 0x3B, 0x12, 0xF0, 0x60]
    for x in range(256):
        py = 0
        for k, lam in enumerate(a3_lams):
            py ^= gf_aes.mul[lam][gf_aes.frob[k][x]]
        check(py == apply_cols(aes3, x), f"AES-3bit Frob poly mismatch at {x}")

    def leaf_cr4_all_alpha(gf, cols):
        tot = 0
        for a in range(1, 256):
            dim = 8 - f2_rank([cols[i] ^ gf.mul[a][1 << i] for i in range(8)])
            if dim >= 2:
                sz = 1 << dim
                tot += (256 // sz) * math.comb(sz, 4)
        return tot

    c_aes_0, c_aes_3 = leaf_cr4_all_alpha(gf_aes, aes_cols), leaf_cr4_all_alpha(gf_aes, aes3)
    c_sm4_0, c_sm4_3 = leaf_cr4_all_alpha(gf_sm4, sm4_cols), leaf_cr4_all_alpha(gf_sm4, sm43)
    check((c_aes_0, c_aes_3, c_sm4_0, c_sm4_3) == (102336, 2176, 307136, 2112), "J22 counts mismatch")
    print(f"  [PASS] J20/J22: AES-3bit=({r_a3},{rg_a3}, Gc={gc_a3}, CR4 {c_aes_0}->{c_aes_3}); SM4-3bit=({r_s3},{rg_s3}, Gc={gc_s3}, CR4 {c_sm4_0}->{c_sm4_3})")

    # J21: 2-bit symmetric double-affine zero leakage
    for lbl, gf, base, fl in [
        ("AES-2bit", gf_aes, aes_cols, [(0, 0), (3, 5)]),
        ("SM4-2bit", gf_sm4, sm4_cols, [(0, 0), (2, 6)]),
    ]:
        M2 = apply_flips(base, fl)
        r2, _, rg2, _ = r_flat_full(gf, M2)
        check((r2, rg2) == (5, 5), f"{lbl} ranks {(r2, rg2)}")
        # Check ALL (alpha1, alpha2) in GF(2^8)* x GF(2^8)* for any block >= 4!
        # Quotient map q(d) = M2(d) * d^{-1}
        quot = [0] + [gf.mul[apply_cols(M2, d)][gf.inv[d]] for d in range(1, 256)]
        mx_da = 0
        for a1 in range(1, 256):
            diff1 = [M2[i] ^ gf.mul[a1][1 << i] for i in range(8)]
            if f2_rank(diff1) > 6:
                continue
            for coset in cosets_of_kernel(diff1):
                z_list = [gf.inv[apply_cols(M2, x)] for x in coset]
                for i in range(len(z_list)):
                    qcnt = Counter(quot[z_list[j] ^ z_list[i]] for j in range(i + 1, len(z_list)))
                    if qcnt:
                        mx_da = max(mx_da, 1 + max(qcnt.values()))
        check(mx_da <= 3, f"{lbl} double-affine max block {mx_da} >= 4")
        print(f"  [PASS] J21 {lbl}: r_flat={r2}, r_flat^Gamma={rg2}, ALL (a1,a2) double-affine max_blk={mx_da} (0 blocks >= 4)")

    # Sparse M*
    mstar_inv = mat_inv(mstar_cols)
    hw_f = sum(bin(c).count("1") for c in mstar_cols)
    hw_i = sum(bin(c).count("1") for c in mstar_inv)
    check(hw_f - 8 == 8 and hw_i - 8 == 19, f"M* XORs {hw_f-8}/{hw_i-8}")
    sstar = [apply_cols(mstar_cols, gf_aes.inv[x]) ^ 0x0A for x in range(256)]
    check(all(sstar[x] != x and sstar[x] != (x ^ 0xFF) for x in range(256)), "S* FP/OFP")
    du_s, nl_s = sbox_du_nl(sstar)
    check((du_s, nl_s) == (4, 112), f"S* DU/NL {(du_s, nl_s)}")
    r_ms, _, rg_ms, _ = r_flat_full(gf_aes, mstar_cols)
    gc_ms = max_2r_gc(gf_aes, mstar_cols)
    check((r_ms, rg_ms, gc_ms) == (6, 5, (5, 5, 4)), f"M* flatness/Gc {(r_ms, rg_ms, gc_ms)}")
    # Univariate Frobenius polynomial check
    lams = [0xFD, 0x6D, 0x9D, 0xDD, 0x11, 0xE8, 0xD6, 0xAF]
    for x in range(256):
        py = 0
        for k, lam in enumerate(lams):
            py ^= gf_aes.mul[lam][gf_aes.frob[k][x]]
        check(py == apply_cols(mstar_cols, x), f"M* Frob poly mismatch at {x}")
    print(f"  [PASS] M*: 8/19 naive XORs, DU={du_s}, NL={nl_s}, 0 FP/OFP, 9/9 poly, r_flat={r_ms}, r_flat^Gamma={rg_ms}, Gc={gc_ms}")

    print(f"\nALL_ALGEBRA_AND_STANDARDS_CHECKS=PASS (elapsed={time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
