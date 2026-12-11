#!/usr/bin/env python3
"""
Self-Contained Zero-Dependency Verifier for Unpeeled 2.0-Round and 2.5-Round
Key-Invariant Pole-Zero Secret D_obs Recovery (Theorem 6).

Compares:
  - Official AES S-box (circulant 0x1F, r_flat=4)  -> 8/8 at 2.0R, 8/8 at 2.5R
  - Non-Circulant AES-NC (ARIA B, r_flat=6)        -> 0/8 at 2.0R, 0/8 at 2.5R
  - Sparse Non-Circulant S* (M*, 8 XORs, r_flat=6) -> 0/8 at 2.0R, 0/8 at 2.5R
  - 3-Bit Perturbed AES-3bit (r_flat=6)            -> 0/8 at 2.0R, 0/8 at 2.5R

Runs cleanly under `python3 -B -W error -O` (zero `assert`-dependent checks).
"""
import time


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


class GF256:
    def __init__(self, poly: int = 0x11B):
        self.mul = [[0] * 256 for _ in range(256)]
        for a in range(256):
            for b in range(256):
                r, aa, bb = 0, a, b
                while bb:
                    if bb & 1:
                        r ^= aa
                    bb >>= 1
                    aa <<= 1
                    if aa & 256:
                        aa ^= poly
                self.mul[a][b] = r
        self.inv = [0] * 256
        for a in range(1, 256):
            for b in range(1, 256):
                if self.mul[a][b] == 1:
                    self.inv[a] = b
                    break
        self.div = [[self.mul[a][self.inv[b]] for b in range(256)] for a in range(256)]


def apply_cols(cols: list[int], x: int) -> int:
    y = 0
    for i, c in enumerate(cols):
        if (x >> i) & 1:
            y ^= c
    return y


def rol8(v: int, r: int) -> int:
    r %= 8
    return ((v << r) | (v >> (8 - r))) & 0xFF


def find_cliques(gf: GF256, tbl: list[int], min_size: int) -> set[tuple[int, ...]]:
    mul, div = gf.mul, gf.div
    cliques = set()
    need_extra = min_size - 2
    for x1 in range(256):
        y1 = tbl[x1]
        for x2 in range(x1 + 1, 256):
            y2 = tbl[x2]
            groups = {}
            for x in range(256):
                if x == x1 or x == x2:
                    continue
                v = div[mul[x ^ x1][tbl[x] ^ y2]][mul[x ^ x2][tbl[x] ^ y1]]
                groups.setdefault(v, []).append(x)
            for xs in groups.values():
                if len(xs) >= need_extra:
                    cliques.add(tuple(sorted([x1, x2] + xs)))
    return cliques


def fit_mobius_pole_and_zero(gf: GF256, tbl: list[int], cl: tuple[int, ...]) -> tuple[int, int]:
    """Fit tbl(x) = (A*x ^ B) / (x ^ P) on clique `cl`; returns (pole P, zero B/A)."""
    mul, div, inv = gf.mul, gf.div, gf.inv
    Aa = div[tbl[cl[0]] ^ tbl[cl[1]]][cl[0] ^ cl[1]]
    Ba = tbl[cl[0]] ^ mul[Aa][cl[0]]
    if all((mul[Aa][x] ^ Ba) == tbl[x] for x in cl):
        return (-1, div[Ba][Aa] if Aa != 0 else -1)
    rows = [[x, 1, tbl[x], mul[x][tbl[x]]] for x in cl[:3]]
    for c in range(3):
        iv = inv[rows[c][c]]
        rows[c] = [mul[v][iv] for v in rows[c]]
        for r in range(3):
            if r != c:
                fac = rows[r][c]
                rows[r] = [rows[r][j] ^ mul[fac][rows[c][j]] for j in range(4)]
    A_fit, B_fit, P_fit = rows[0][3], rows[1][3], rows[2][3]
    zero = div[B_fit][A_fit] if A_fit != 0 else -1
    return (P_fit, zero)


def test_20r(gf: GF256, S_base: list[int], c1: int, keys: list[int], label: str) -> tuple[int, list[tuple[int, int]]]:
    hits = 0
    margins = []
    for k1 in keys:
        s2 = [S_base[gf.mul[c1][S_base[x]] ^ k1] for x in range(256)]
        true_D = next(x for x in range(256) if (gf.mul[c1][S_base[x]] ^ k1) == 0)
        cliques = find_cliques(gf, s2, min_size=11)
        votes = {}
        for cl in cliques:
            pole, _ = fit_mobius_pole_and_zero(gf, s2, cl)
            w = len(cl) * (len(cl) - 1) * (len(cl) - 2) * (len(cl) - 3) // 24
            votes[pole] = votes.get(pole, 0) + w
        top = sorted(votes.items(), key=lambda kv: -kv[1])[:2]
        hit = bool(top) and top[0][0] == true_D
        hits += int(hit)
        w1 = top[0][1] if len(top) >= 1 else 0
        w2 = top[1][1] if len(top) >= 2 else 0
        margins.append((w1, w2))
    print(f"  2.0R {label:12s}: Top-1 pole recovery = {hits}/{len(keys)} | top1/runner-up = {margins}")
    return hits, margins


def test_25r(gf: GF256, S_base: list[int], c1: int, c2: int, key_pairs: list[tuple[int, int]], label: str) -> tuple[int, list[tuple[int, int]]]:
    hits = 0
    margins = []
    for k1, k2 in key_pairs:
        s25 = [gf.inv[gf.mul[c2][S_base[gf.mul[c1][S_base[x]] ^ k1]] ^ k2] for x in range(256)]
        true_D = next(x for x in range(256) if (gf.mul[c1][S_base[x]] ^ k1) == 0)
        cliques = find_cliques(gf, s25, min_size=10)
        votes = {}
        for cl in cliques:
            _, zero = fit_mobius_pole_and_zero(gf, s25, cl)
            w = len(cl) * (len(cl) - 1) * (len(cl) - 2) * (len(cl) - 3) // 24
            votes[zero] = votes.get(zero, 0) + w
        top = sorted(votes.items(), key=lambda kv: -kv[1])[:2]
        hit = bool(top) and top[0][0] == true_D
        hits += int(hit)
        w1 = top[0][1] if len(top) >= 1 else 0
        w2 = top[1][1] if len(top) >= 2 else 0
        margins.append((w1, w2))
    print(f"  2.5R {label:12s}: Top-1 zero recovery = {hits}/{len(key_pairs)} | top1/runner-up = {margins}")
    return hits, margins


def verify_all_255_keys_punctured_weights(gf: GF256, aes_cols: list[int], s_aes: list[int]) -> tuple[int, int]:
    """Exhaustive check across ALL 255 non-degenerate keys (and 255*256 2.5R pairs) of the exact u = D^-1 puncture."""
    from collections import Counter
    import math

    # G_{0x02}(u) = Aff_lin((0x02 * Aff_lin(u))^-1)
    level = {}
    for u in range(1, 256):
        g = apply_cols(aes_cols, gf.inv[gf.mul[0x02][apply_cols(aes_cols, u)]])
        mu = gf.mul[u][g]
        level.setdefault(mu, set()).add(u)
    u13, u12, u10 = level[0xD4], level[0x88], level[0x5B]
    check((len(u13), len(u12), len(u10)) == (13, 12, 10), "G_02 clique sizes mismatch")

    w20_hist = Counter()
    for D in range(1, 256):
        u_miss = gf.inv[D]
        s13 = len(u13) - (1 if u_miss in u13 else 0)
        s12 = len(u12) - (1 if u_miss in u12 else 0)
        w20 = (math.comb(s13, 4) if s13 >= 11 else 0) + (math.comb(s12, 4) if s12 >= 11 else 0)
        w20_hist[w20] += 1
    check(dict(w20_hist) == {1210: 230, 1045: 12, 990: 13}, f"2.0R 255-key weight hist mismatch: {dict(w20_hist)}")

    # 2.5R double puncture: missing u = D^-1 AND Round-2.5 pole u_p (any point in F_256* \ {u_miss} or pole=D_obs)
    min_w25 = 10**9
    for D in range(1, 256):
        u_miss = gf.inv[D]
        for u_p in range(0, 256):  # u_p == 0 represents pole at x = D_obs (adds D_obs to all cliques)
            if u_p == u_miss:
                continue
            if u_p == 0:
                s13 = len(u13) - (1 if u_miss in u13 else 0) + 1
                s12 = len(u12) - (1 if u_miss in u12 else 0) + 1
                s10 = len(u10) - (1 if u_miss in u10 else 0) + 1
            else:
                s13 = len(u13) - (1 if u_miss in u13 else 0) - (1 if u_p in u13 else 0)
                s12 = len(u12) - (1 if u_miss in u12 else 0) - (1 if u_p in u12 else 0)
                s10 = len(u10) - (1 if u_miss in u10 else 0) - (1 if u_p in u10 else 0)
            w25 = sum(math.comb(s, 4) for s in (s13, s12, s10) if s >= 10)
            if w25 < min_w25:
                min_w25 = w25
    check(min_w25 == 990, f"2.5R double-puncture worst-case weight mismatch: {min_w25}")
    print(f"  [PASS] All 255 non-degenerate keys (u = D^-1 puncture): 2.0R weights={dict(sorted(w20_hist.items()))}; 2.5R double-puncture min_weight={min_w25}")
    # Return one worst-case k1 with D^-1 in u13 and one with D^-1 in u12
    k1_in_u13 = gf.mul[0x02][s_aes[gf.inv[min(u13)]]]
    k1_in_u12 = gf.mul[0x02][s_aes[gf.inv[min(u12)]]]
    return k1_in_u13, k1_in_u12


def main() -> None:
    t0 = time.perf_counter()
    gf = GF256(0x11B)
    aes_cols = [rol8(0x1F, i) for i in range(8)]
    aria_B_cols = [0xAC, 0xC5, 0x12, 0xCF, 0x5B, 0x5F, 0x85, 0xEE]
    mstar_cols = [0x50, 0x0C, 0x81, 0x02, 0x04, 0xA0, 0xC2, 0x31]
    aes3_cols = list(aes_cols)
    for j, b in [(0, 1), (3, 4), (5, 6)]:
        aes3_cols[j] ^= 1 << b

    s_aes = [apply_cols(aes_cols, gf.inv[x]) ^ 0x63 for x in range(256)]
    s_nc = [apply_cols(aria_B_cols, gf.inv[x]) ^ 0x63 for x in range(256)]
    s_star = [apply_cols(mstar_cols, gf.inv[x]) ^ 0x0A for x in range(256)]
    s_aes3 = [apply_cols(aes3_cols, gf.inv[x]) ^ 0x63 for x in range(256)]

    print("=== EXHAUSTIVE 255-KEY PUNCTURED WEIGHT PROOF (u = D^-1) ===")
    k1_u13, k1_u12 = verify_all_255_keys_punctured_weights(gf, aes_cols, s_aes)

    # 8 keys covering generic keys + worst-case keys with D^-1 inside U_13 and U_12
    keys_20 = [0x00, 0x17, 0x33, 0x5B, 0x7E, 0x91, k1_u13, k1_u12]
    keys_25 = [
        (0x00, 0x11), (0x17, 0x42), (0x33, 0x7A), (0x5B, 0x00),
        (0x7E, 0x99), (0x91, 0xC3), (k1_u13, 0x94), (k1_u12, 0x86),
    ]

    print("\n=== 2.0-ROUND UNPEELED POLE RECOVERY (c=0x02, cl>=11) ===")
    h20_aes, m20_aes = test_20r(gf, s_aes, 0x02, keys_20, "AES (0x1F)")
    h20_nc, _ = test_20r(gf, s_nc, 0x02, keys_20, "AES-NC (B)")
    h20_ms, _ = test_20r(gf, s_star, 0x02, keys_20, "S* (M*)")
    h20_3b, _ = test_20r(gf, s_aes3, 0x02, keys_20, "AES-3bit")
    check((h20_aes, h20_nc, h20_ms, h20_3b) == (8, 0, 0, 0), "2.0R recovery mismatch")
    check(all(w1 >= 990 and w1 > w2 for w1, w2 in m20_aes), f"2.0R margin check failed: {m20_aes}")

    print("\n=== 2.5-ROUND UNPEELED ZERO RECOVERY (c1=0x02, c2=0x03, cl>=10) ===")
    h25_aes, m25_aes = test_25r(gf, s_aes, 0x02, 0x03, keys_25, "AES (0x1F)")
    h25_nc, _ = test_25r(gf, s_nc, 0x02, 0x03, keys_25, "AES-NC (B)")
    h25_ms, _ = test_25r(gf, s_star, 0x02, 0x03, keys_25, "S* (M*)")
    h25_3b, _ = test_25r(gf, s_aes3, 0x02, 0x03, keys_25, "AES-3bit")
    check((h25_aes, h25_nc, h25_ms, h25_3b) == (8, 0, 0, 0), "2.5R recovery mismatch")
    check(all(w1 >= 990 and w1 > w2 for w1, w2 in m25_aes), f"2.5R margin check failed: {m25_aes}")

    print(f"\nALL_MULTIROUND_RECOVERY_CHECKS=PASS (elapsed={time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
