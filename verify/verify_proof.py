#!/usr/bin/env python3
"""
Standalone exact rational verifier for the finite computational premises in the proof of
the Brown-Erdos-Sos (10, 8) conjecture: pi(8) = lim_{n -> inf} f^{(3)}(n; 10, 8) / n^2 = 3 / 16.

Requires Python 3.8+ (standard library only) and a C compiler (clang, gcc, or cc).
All proof-critical checks use explicit exceptions (never Python `assert`), so running
under `python3 -O` executes every check identically.

Verifies in 100% exact integer / Fraction arithmetic (zero floating-point tolerances):
1. Weight certificate bounds 0 <= W2 <= W1 <= 1 (common denominator D = 144,
   64 nonzero entries in W1, 26 nonzero entries in W2) and W1 = W2 = 0 on all
   12 infinite-multiplicity claim sets.
2. Independent C closure & generation audit (`audit_closure.c`, zero automorphism pruning):
   - All 5,683 rows of `clusters_C1_5683.txt` are simple, uniform, support-covered,
     G_8^(3)-free, pairwise non-isomorphic (max |V| = 21, max |E| = 19), and include
     the single-edge seed.
   - All 57,701 compatible unordered pairs of eligible roots (115,402 oriented external
     gluings -> 5,561 types) and all 2,058 valid internal identifications (from 142,239
     zero-claim roots -> 505 types, 384 common; 1 + 5,561 + 505 - 384 = 5,683) land
     inside the catalogue with 0 unreached rows, proving C_1 = F'_{R_8}(3, 8) exactly.
3. Independent C brute-force row audit (`audit_all_5683.c`) and Python cross-check:
   all 5,683 Phase-1 clusters are G_8^(3)-free, match their exact claim histograms,
   and satisfy 144 * sum W1 >= 384 * |E| (30 tight).
4. Independent reconstruction of all 1,614 oriented external Phase-2 gluings (807 root
   combinations, 1,120 distinct labelled outputs, 294 isomorphism classes: 10 with 6 edges,
   75 with 7 edges, 209 with 9 edges) from the 62 tight participating C_1 clusters (157
   rooted pairs):
   - Across all 294 classes (14,475 unordered vertex pairs, 7,730 simple edge-count-
     preserving identifications), 0 identifications are G_8^(3)-free.
   - All 1,120 labelled outputs and all 294 classes are G_8^(3)-free and satisfy
     144 * sum W2 >= 384 * |E| (8 tight classes).
5. Exhaustive DFS verification (zero maximal-sequence reductions assumed) of all 176
   admissible nonzero-weight (Type-1, Type-2) pair multisets (lengths 0:1, 1:90, 2:81, 3:4):
   maximum total weight is exactly 144/144 = 1.
6. Exact integer verification of the 4-cluster, 8-pair dual certificate proving that the
   earlier one-weight LP optimum on C_1 is at most 13272/5053 (historical comparison only).
"""

import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from functools import lru_cache

DIR = os.path.dirname(os.path.abspath(__file__))


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def popcount(x):
    return x.bit_count() if hasattr(int, "bit_count") else bin(x).count("1")


def sm(lst):
    m = 0
    for x in lst:
        m |= 1 << (x - 1)
    return m


def add_set(R, smask, k=8):
    keep = (1 << (k + 1)) - 1
    T = R
    for j in range(1, k):
        if (smask >> (j - 1)) & 1:
            T |= R << j
    return T & keep


def hitting_time(smask, k=8):
    kbit = 1 << k
    R = 1
    for h in range(1, k + 1):
        R = add_set(R, smask, k)
        if R & kbit:
            return h
    return None


def is_G8_free_bruteforce(N, E):
    edge_masks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in E]
    m = len(edge_masks)
    for l in range(1, min(m, 8) + 1):
        max_v = (l + 1) if l < 8 else 10
        for comb in itertools.combinations(edge_masks, l):
            vm = 0
            for em in comb:
                vm |= em
            if popcount(vm) <= max_v:
                return False
    return True


def claims_bruteforce(N, E, k=8):
    edge_masks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in E]
    m = len(edge_masks)
    c = {(u, v): 1 for u in range(N) for v in range(u + 1, N)}
    for l in range(1, min(m, k - 1) + 1):
        for comb in itertools.combinations(edge_masks, l):
            vm = 0
            for em in comb:
                vm |= em
            if popcount(vm) == l + 2:
                vs = [v for v in range(N) if (vm >> v) & 1]
                bit = 1 << l
                for i in range(len(vs)):
                    for j in range(i + 1, len(vs)):
                        c[(vs[i], vs[j])] |= bit
    return c


def join_has_8(c0, c1):
    for i in range(9):
        if ((c0 >> i) & 1) and ((c1 >> (8 - i)) & 1):
            return True
    return False


def rename_edges(E, perm):
    return tuple(sorted(tuple(sorted((perm[a], perm[b], perm[c]))) for a, b, c in E))


@lru_cache(None)
def canonical_form(N, E):
    links = [[tuple(y for y in e if y != x) for e in E if x in e] for x in range(N)]

    def visit(colors):
        while True:
            sig = [
                (colors[x], tuple(sorted(tuple(sorted(colors[y] for y in l)) for l in links[x])))
                for x in range(N)
            ]
            table = {s: i for i, s in enumerate(sorted(set(sig)))}
            new = tuple(table[s] for s in sig)
            if new == colors:
                break
            colors = new
        if len(table) == N:
            return rename_edges(E, colors)
        _, col = min((cnt, c) for c, cnt in Counter(colors).items() if cnt > 1)
        return min(
            visit(tuple(N if y == x else v for y, v in enumerate(colors)))
            for x in range(N)
            if colors[x] == col
        )

    return visit((0,) * N)


def verify_historical_one_weight_dual(C1, unlimited_masks):
    """Verify the 4-cluster, 8-pair dual certificate proving t <= 13272/5053 for R_8 alone."""
    cluster_mults = [(12, 198), (754, 720), (854, 60), (1767, 43)]
    pair_mults = [
        ((sm([1, 2, 3, 5]),), 7848),
        ((sm([1, 2, 3, 5, 7]),), 774),
        ((sm([4]), sm([1, 2, 3, 5])), 792),
        ((sm([2, 4]), sm([3, 5, 7])), 198),
        ((sm([1, 2, 4]), sm([3, 5])), 1980),
        ((sm([3, 5]), sm([1, 2, 4, 6])), 900),
        ((sm([1, 3, 5]), sm([4, 6])), 720),
        ((sm([2, 4, 6]), sm([3, 5, 7])), 60),
    ]
    # Check every pair constraint is R_8-admissible (no two eligible, 8 not in Minkowski sum)
    for masks, mult in pair_mults:
        require(mult > 0, "Non-positive dual multiplier")
        require(sum((m & 3) != 0 for m in masks) <= 1, f"Dual pair constraint violates R8: {masks}")
        R = 1
        for m in masks:
            R = add_set(R, m, 8)
        require((R & (1 << 8)) == 0, f"Dual pair constraint reaches 8: {masks}")

    lhs_coeff = [0] * 128
    edge_sum = 0
    for row_1based, mult in cluster_mults:
        N, m, items, _ = C1[row_1based - 1]
        edge_sum += mult * m
        for s, cnt in items:
            if s not in unlimited_masks:
                lhs_coeff[s] += mult * cnt

    rhs_coeff = [0] * 128
    rhs_total = 0
    for masks, mult in pair_mults:
        rhs_total += mult
        for s in masks:
            require(s not in unlimited_masks, f"Unlimited mask in dual constraint: {s}")
            rhs_coeff[s] += mult

    for s in range(128):
        require(
            lhs_coeff[s] == rhs_coeff[s],
            f"Dual certificate coefficient mismatch at mask {s}: lhs={lhs_coeff[s]} rhs={rhs_coeff[s]}",
        )
    require(edge_sum == 5053 and rhs_total == 13272, f"Unexpected dual bound {rhs_total}/{edge_sum}")
    return edge_sum, rhs_total


def main():
    cert_path = os.path.join(DIR, "bes8_cert.json")
    c1_path = os.path.join(DIR, "clusters_C1_5683.txt")
    audit_row_src = os.path.join(DIR, "audit_all_5683.c")
    audit_closure_src = os.path.join(DIR, "audit_closure.c")

    for path in (cert_path, c1_path, audit_row_src, audit_closure_src):
        require(os.path.exists(path), f"Missing required verification file: {path}")

    cc = shutil.which("clang") or shutil.which("gcc") or shutil.which("cc")
    require(cc is not None, "A C compiler (clang, gcc, or cc) is required for complete verification.")

    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    D = cert["D"]
    require(isinstance(D, int) and D == 144, f"Expected D=144, got {D!r}")
    W1_num = cert["W1_num"]
    W2_num = cert["W2_num"]
    require(
        isinstance(W1_num, list) and isinstance(W2_num, list) and len(W1_num) == 128 and len(W2_num) == 128,
        "W1_num and W2_num must be 128-element integer lists",
    )
    require(
        all(isinstance(x, int) and not isinstance(x, bool) for x in W1_num + W2_num),
        "All weight numerators must be exact integers",
    )

    base_rules = [(sm([1]), sm([1])), (sm([1]), sm([2])), (sm([2]), sm([2]))]
    r2_exact = [
        (sm([1]), sm([4, 6])),
        (sm([1, 3]), sm([4, 6])),
        (sm([1, 3]), sm([3, 4, 6])),
        (sm([1, 2, 4]), sm([3, 5])),
        (sm([1]), sm([3, 5])),
        (sm([1, 2]), sm([3, 5])),
    ]
    fset = set()
    for a, b in r2_exact:
        fset.add((a, b))
        fset.add((b, a))

    # 1. Verify bounds and zero weights on non-live sets
    unlimited_masks = set()
    for s in range(128):
        h = hitting_time(s, 8)
        for am, bm in base_rules:
            if (s & am) == am and (s & bm) == bm:
                h = 2 if h is None else min(h, 2)
        if h is None:
            unlimited_masks.add(s)
            require(W1_num[s] == 0 and W2_num[s] == 0, f"Non-live set {s} has nonzero weight!")
        require(0 <= W2_num[s] <= W1_num[s] <= D, f"Weight bounds violated at mask {s}")
    nz1_cnt = sum(x > 0 for x in W1_num)
    nz2_cnt = sum(x > 0 for x in W2_num)
    require(
        len(unlimited_masks) == 12 and nz1_cnt == 64 and nz2_cnt == 26,
        f"Unexpected mask counts: unlimited={len(unlimited_masks)}, nz1={nz1_cnt}, nz2={nz2_cnt}",
    )
    print(
        f"[PASS] 1. Weight bounds 0 <= W2 <= W1 <= 1 (D={D}, {nz1_cnt} nonzero in W1, "
        f"{nz2_cnt} nonzero in W2) and W1 = W2 = 0 on all {len(unlimited_masks)} infinite-multiplicity sets."
    )

    # 2. Required independent C audits: (a) complete C1 closure & generation, (b) brute-force row claims & W1
    with tempfile.TemporaryDirectory() as tmpd:
        closure_bin = os.path.join(tmpd, "audit_closure_bin")
        row_bin = os.path.join(tmpd, "audit_all_5683_bin")
        w1_tmp = os.path.join(tmpd, "w1_num_144.txt")
        with open(w1_tmp, "w", encoding="utf-8") as fw:
            fw.write(" ".join(map(str, W1_num)))

        subprocess.run([cc, "-O3", "-Wall", "-Wextra", "-Werror", audit_closure_src, "-o", closure_bin], check=True)
        out_closure = subprocess.check_output([closure_bin, c1_path], text=True).strip()
        print(f"[PASS] 2. {out_closure}")

        subprocess.run([cc, "-O2", "-Wall", "-Wextra", "-Werror", audit_row_src, "-o", row_bin], check=True)
        out_rows = subprocess.check_output([row_bin, c1_path, w1_tmp], text=True).strip()
        print(f"[PASS] 3. {out_rows}")

    # 3. Load and cross-check all 5,683 C1 clusters in Python
    C1 = []
    req_mul = (8 * D) // 3
    require(req_mul * 3 == 8 * D, "8*D must be divisible by 3")
    tight_c1 = 0
    with open(c1_path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            left, right = line.split("|")
            toks = left.split()
            N, m = int(toks[0]), int(toks[1])
            items = [(int(tok.split(":")[0]), int(tok.split(":")[1])) for tok in toks[2:]]
            edges = [tuple(int(x) for x in e.split(",")) for e in right.strip().split()]
            require(len(edges) == m, f"Edge count mismatch in C1 row {len(C1)}")
            tot = sum(cnt * W1_num[s] for s, cnt in items)
            require(tot >= req_mul * m, f"C1 cluster {len(C1)} fails bound: {tot} < {req_mul * m}")
            if tot == req_mul * m:
                tight_c1 += 1
            C1.append((N, m, items, edges))
    require(len(C1) == 5683 and tight_c1 == 30, f"Unexpected C1 counts: len={len(C1)}, tight={tight_c1}")

    # 4. Verify tightness of all participating R2 clusters & generate all Phase-2 clusters
    active_masks = sorted({a for a, _ in r2_exact} | {b for _, b in r2_exact})
    by_mask = {s: [] for s in active_masks}
    for idx, (N, m, items, edges) in enumerate(C1):
        for s, _ in items:
            if s in by_mask:
                by_mask[s].append(idx)

    part_ids = set().union(*by_mask.values())
    require(len(part_ids) == 62, f"Expected 62 participating C1 clusters, got {len(part_ids)}")
    part_claims = {}
    rooted_pairs = 0
    for idx in part_ids:
        N, m, items, edges = C1[idx]
        require(N == m + 2, f"Participating cluster {idx} not tight: N={N}, m={m}")
        require(is_G8_free_bruteforce(N, edges), f"Participating cluster {idx} not G8-free")
        bf_c = claims_bruteforce(N, edges, 8)
        part_claims[idx] = bf_c
        for cm in bf_c.values():
            if ((cm >> 1) & 0x7F) in by_mask:
                rooted_pairs += 1
    require(rooted_pairs == 157, f"Expected 157 active rooted pairs, got {rooted_pairs}")

    unoriented_combos = 0
    oriented_gluings = 0
    c2_labelled = set()
    c2_iso = {}
    for s1, s2 in r2_exact:
        m1 = (s1 << 1) | 1
        m2 = (s2 << 1) | 1
        for i1 in by_mask[s1]:
            N1, E1 = C1[i1][0], C1[i1][3]
            c1_map = part_claims[i1]
            p1s = [p for p, cm in c1_map.items() if cm == m1]
            for i2 in by_mask[s2]:
                N2, E2 = C1[i2][0], C1[i2][3]
                require(len(E1) + len(E2) in (6, 7, 9), f"Unexpected |E1|+|E2|={len(E1)+len(E2)}")
                c2_map = part_claims[i2]
                p2s = [p for p, cm in c2_map.items() if cm == m2]
                for a0, b0 in p1s:
                    for a1, b1 in p2s:
                        require(
                            not join_has_8(c1_map[(a0, b0)], c2_map[(a1, b1)]),
                            "Active pair violates sum-8 avoidance",
                        )
                        unoriented_combos += 1
                        for u1, v1 in ((a1, b1), (b1, a1)):
                            oriented_gluings += 1
                            mp = [0] * N2
                            mp[u1] = a0
                            mp[v1] = b0
                            nxt = N1
                            for x in range(N2):
                                if x != u1 and x != v1:
                                    mp[x] = nxt
                                    nxt += 1
                            N_new = nxt
                            E_new = tuple(
                                sorted(set(E1) | {tuple(sorted((mp[a], mp[b], mp[c]))) for a, b, c in E2})
                            )
                            require(len(E_new) == len(E1) + len(E2), "Edge collision in external Phase-2 gluing")
                            require(N_new == len(E_new) + 2, "Phase-2 external gluing not tight")
                            sig = (N_new, E_new)
                            if sig not in c2_labelled:
                                c2_labelled.add(sig)
                                require(is_G8_free_bruteforce(N_new, E_new), "Phase-2 gluing not G8-free")
                                bf_new = claims_bruteforce(N_new, E_new, 8)
                                tot_w2 = sum(W2_num[(cm >> 1) & 0x7F] for cm in bf_new.values())
                                require(
                                    tot_w2 >= req_mul * len(E_new),
                                    f"C2 labelled fails W2 bound: {tot_w2} < {req_mul * len(E_new)}",
                                )
                                canon = canonical_form(N_new, E_new)
                                if (N_new, canon) not in c2_iso:
                                    c2_iso[(N_new, canon)] = (tot_w2, len(E_new))

    require(unoriented_combos == 807 and oriented_gluings == 1614, "Unexpected Phase-2 gluing counts")
    require(len(c2_labelled) == 1120 and len(c2_iso) == 294, "Unexpected Phase-2 distinct/isomorphism counts")

    # Exhaustive all-pairs internal-identification check on all 294 isomorphism classes
    total_pairs = 0
    simple_ident = 0
    tight_c2 = 0
    edge_hist = Counter()
    for (N_new, canon), (tot_w2, m_new) in c2_iso.items():
        edge_hist[m_new] += 1
        if tot_w2 == req_mul * m_new:
            tight_c2 += 1
        for u in range(N_new):
            for v in range(u + 1, N_new):
                total_pairs += 1
                qmp = [x if x < v else (u if x == v else x - 1) for x in range(N_new)]
                qE = set()
                ok_e = True
                for a, b, c in canon:
                    na, nb, nc = sorted((qmp[a], qmp[b], qmp[c]))
                    if na == nb or nb == nc:
                        ok_e = False
                        break
                    qE.add((na, nb, nc))
                if ok_e and len(qE) == m_new:
                    simple_ident += 1
                    require(
                        not is_G8_free_bruteforce(N_new - 1, sorted(qE)),
                        "Unexpected G8-free internal identification in C2!",
                    )

    require(total_pairs == 14475 and simple_ident == 7730 and tight_c2 == 8, "Unexpected C2 identification/equality counts")
    require(dict(sorted(edge_hist.items())) == {6: 10, 7: 75, 9: 209}, f"Unexpected C2 edge histogram: {edge_hist}")
    print(
        f"[PASS] 4. Independently verified Phase-2 family C2 from scratch:\n"
        f"          - {len(part_ids)} tight participating C1 clusters ({rooted_pairs} rooted pairs),\n"
        f"          - {unoriented_combos} root combinations, {oriented_gluings} oriented gluings, "
        f"{len(c2_labelled)} distinct labelled outputs, {len(c2_iso)} isomorphism classes "
        f"(6 edges: {edge_hist[6]}, 7 edges: {edge_hist[7]}, 9 edges: {edge_hist[9]}),\n"
        f"          - {total_pairs} vertex pairs ({simple_ident} simple edge-count-preserving identifications), "
        f"0 G_8^(3)-free internal identifications,\n"
        f"          - 100% G_8^(3)-free and 144*sum W2 >= 384*|E| ({tight_c2} tight classes)."
    )

    # 5. Exhaustive DFS verification of ALL valid (Type-1, Type-2) pair multisets (no reduction assumed)
    nz1 = [s for s in range(128) if W1_num[s] > 0]
    nz2 = [s for s in range(128) if W2_num[s] > 0]
    items_all = [(1, s) for s in nz1] + [(2, s) for s in nz2]
    n_seqs = 0
    max_sum = 0
    by_len = Counter()
    kbit = 1 << 8

    def dfs_all(idx, R, cur_sum, has12, m1_list, depth):
        nonlocal n_seqs, max_sum
        if cur_sum > max_sum:
            max_sum = cur_sum
        require(cur_sum <= D, f"Pair sum exceeded D: {cur_sum} > {D}")
        n_seqs += 1
        by_len[depth] += 1
        for j in range(idx, len(items_all)):
            tp, s = items_all[j]
            s12 = (s & 3) != 0
            if s12 and has12:
                continue
            if tp == 1 and any((s, prev) in fset for prev in m1_list):
                continue
            R2 = add_set(R, s, 8)
            if R2 & kbit:
                continue
            w_add = W1_num[s] if tp == 1 else W2_num[s]
            dfs_all(j, R2, cur_sum + w_add, has12 or s12, m1_list + ([s] if tp == 1 else []), depth + 1)

    dfs_all(0, 1, 0, False, [], 0)
    require(n_seqs == 176 and max_sum == D and dict(sorted(by_len.items())) == {0: 1, 1: 90, 2: 81, 3: 4},
            f"Unexpected pair-DFS result: n_seqs={n_seqs}, max_sum={max_sum}, by_len={by_len}")
    print(
        f"[PASS] 5. Exhaustively verified ALL {n_seqs} valid (Type-1, Type-2) nonzero-weight pair multisets "
        f"(by length {dict(sorted(by_len.items()))}): max sum = {Fraction(max_sum, D)} <= 1."
    )

    # 6. Exact integer dual certificate for the earlier one-weight LP optimum on C_1 (t <= 13272/5053)
    denom_old, numer_old = verify_historical_one_weight_dual(C1, unlimited_masks)
    print(
        f"[PASS] 6. Verified 4-cluster / 8-pair exact dual certificate for the earlier one-weight LP "
        f"on C1: {denom_old}*t <= {numer_old} (t <= {numer_old}/{denom_old})."
    )

    print(
        "\nALL FINITE COMPUTATIONAL PREMISES VERIFIED IN 100% EXACT INTEGER ARITHMETIC:\n"
        "  - C1 = F'_{R8}(3,8) completeness, pairwise non-isomorphism, closure, and generation (5,683 types),\n"
        "  - Exact G_8^(3)-freeness, claims, and W1 >= (8/3)|E| across all 5,683 C1 types,\n"
        "  - Exact C2 reconstruction (294 types, 0 valid internal identifications) and W2 >= (8/3)|E|,\n"
        "  - Exhaustive pair-multiset capacity sum W <= 1 across all 176 positive multisets."
    )


if __name__ == "__main__":
    main()
