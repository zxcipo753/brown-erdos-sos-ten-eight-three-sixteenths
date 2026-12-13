[![Lean 4 Quadruple-Kernel](https://img.shields.io/badge/Lean%204.35.0-Quadruple--Kernel%20%2B%20nanoda__bin%20(24%2C190%20decls%2C%200%20err)-brightgreen)](#lean-4-formalization-exact-scope-and-audit)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo-10.5281%2Fzenodo.25168928-blue)](https://doi.org/10.5281/zenodo.25168928)

# The $(10,8)$-problem of Brown, Erdős and Sós

**Authors:** Peiwei Wu and Qian Peng (corresponding author: `qianpeng@student.unimelb.edu.au`)  
**Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25168928](https://doi.org/10.5281/zenodo.25168928)

This repository contains the manuscript, exact rational certificate, independent C/Python verification suite, and machine-checked Lean 4 formalization resolving the Brown–Erdős–Sós $(10,8)$ conjecture (Pikhurko–Sun, *European J. Combin.* 135 (2026), 104364, Conjecture 1.3):

$$\pi(8) := \lim_{n \to \infty} \frac{f^{(3)}(n; 10, 8)}{n^2} = \frac{3}{16}.$$

Specifically, we prove that every $n$-vertex $\mathcal{G}_8^{(3)}$-free $3$-uniform hypergraph $G$ satisfies

$$|E(G)| \le \frac{3}{8}\binom{n}{2} < \frac{3}{16} n^2 \qquad (n \ge 1),$$

which combined with the asymptotic reduction of Delcourt–Postle and the matching lower bound $\pi(8) \ge 3/16$ of Pikhurko–Sun establishes $\pi(8) = 3/16$.

## Method Overview

To bypass the cluster-explosion barrier encountered by recursive monotone merging rules (Bodnár–Pikhurko–Sun–Wang–Zeng, `arXiv:2610.03323`), we introduce a **two-phase non-monotone matching cluster-weighting framework**:

1. **Phase 1 ($\mathcal{R}_8$-closure):** Iteratively merge edge-disjoint parts under $\mathcal{R}_8 = \{1\mid 1,\; 1\mid 2,\; 2\mid 2\}$, producing a partition $\mathcal{P}_1$ whose clusters all lie in the finite universal closure $\mathcal{C}_1 = \mathfrak{F}'_{\mathcal{R}_8}(3, 8)$ ($5{,}683$ non-isomorphic clusters, $\max |V| = 21$, $\max |E| = 19$).
2. **Phase 2 (One-shot maximal exact $\mathcal{R}_2$-matching):** Form a maximal matching of disjoint pairs of Phase-1 clusters along six **exact** claim-set rules $\mathcal{R}_2$:
   - $(\{0,1\}, \{0,4,6\})$, $(\{0,1,3\}, \{0,4,6\})$, $(\{0,1,3\}, \{0,3,4,6\})$,
   - $(\{0,1,2,4\}, \{0,3,5\})$, $(\{0,1\}, \{0,3,5\})$, $(\{0,1,2\}, \{0,3,5\})$.
   This yields $\mathcal{P}_2 = \mathcal{U} \sqcup \mathcal{M}$ (Type-1 unmatched clusters $\mathcal{U}$ and Type-2 matched clusters $\mathcal{M}$) with zero cascading merges.
3. **Exact Rational Certificate ($D = 144$):** A joint weight pair $(W_1, W_2)$ with common denominator $144$ ($144 \cdot \frac{8}{3} = 384 \in \mathbb{Z}$; $64$ nonzero entries in $W_1$, $26$ nonzero entries in $W_2$) verified in 100% exact integer arithmetic across all $5{,}683$ Phase-1 clusters ($30$ tight), all $294$ Phase-2 gluing classes ($8$ tight; $1{,}614$ oriented gluings, $1{,}120$ distinct labelled outputs, $0$ valid internal vertex identifications across all $14{,}475$ vertex pairs / $7{,}730$ simple edge-count-preserving identifications), and all $176$ valid nonzero-weight pair multisets (maximum weight $144/144 = 1$).

## Repository Layout

- `main.tex`, `main.pdf` — Self-contained manuscript (including the complete explicit $D=144$ weight certificate table and the compact 4-cluster / 8-pair dual certificate for the earlier one-weight optimum $t = 13272/5053$).
- `verify/` — Standalone C/Python exact-arithmetic verification suite (Python 3.8+ standard library + C compiler):
  - `bes8_cert.json` — Exact integer numerators of $144 W_1$ and $144 W_2$. *(Note: the metadata field `"pair_constraints_count": 277` records the number of maximal weight-dominance-reduced LP pair constraints across all 116 bounded-multiplicity masks—39 of length 1, 222 of length 2, and 16 of length 3—used when formulating the solver LP; the independent verification step does not rely on any dominance or maximality reduction and instead exhaustively checks all 176 admissible multisets over the 90 positive entries of the certificate.)*
  - `clusters_C1_5683.txt` — All $5{,}683$ Phase-1 clusters in $\mathfrak{F}'_{\mathcal{R}_8}(3, 8)$ with exact claim histograms.
  - `verify_proof.py` — End-to-end exact rational/integer verifier. All proof-critical checks use explicit exceptions (not Python `assert`, so `-O` cannot disable them) and require both compiled C auditors (`audit_closure.c` and `audit_all_5683.c`) to succeed. Also verifies the 4-cluster / 8-pair exact dual certificate proving $5{,}053 t \le 13{,}272$ for the earlier one-weight LP.
  - `audit_closure.c` — Independent, zero-automorphism-pruning C closure-and-generation auditor verifying pairwise non-isomorphism of all $5{,}683$ rows, all $57{,}701$ compatible unordered root pairs ($115{,}402$ oriented external gluings $\to 5{,}561$ types), all $142{,}239$ empty-positive-claim roots ($2{,}058$ valid internal identifications $\to 505$ types, $384$ common; $1 + 5{,}561 + 505 - 384 = 5{,}683$, $0$ unreached rows).
  - `audit_all_5683.c` — Independent C brute-force auditor verifying $\mathcal{G}_8^{(3)}$-freeness, exact claim histograms, and the $W_1$ inequality on all $5{,}683$ Phase-1 clusters.
  - `bes8_gen.c` — Hardened independent C enumerator reproducing all $5{,}683$ Phase-1 clusters byte-for-byte from scratch in ~50 s (enforcing all parameter/capacity bounds and refusing to write a partial catalogue on truncation).
- `lean/` — Complete `BESPi8` Lean 4.35.0 formalization (`34` `.lean` files, `57,522` lines), generator/crosscheck scripts, and quadruple-kernel audit logs (`lean_audit_report.json`, `axioms_report.txt`, `leanchecker_report.txt`, `leanchecker_paranoid_report.txt`, `nanoda_report.txt`). The compressed proof-term export (`bes_pi8_export.ndjson.gz`) is attached directly to the GitHub Release.

## Reproducing the Verification

### 1. Complete Exact C/Python Verification (~5 seconds)

Requires Python 3.8+ (standard library only) and a C compiler (`clang`, `gcc`, or `cc`). Works identically under `python3 -O`:

```bash
python3 verify/verify_proof.py
```

### 2. Optional Independent C Enumeration of $\mathcal{C}_1 = \mathfrak{F}'_{\mathcal{R}_8}(3, 8)$ (~50 seconds)

Use a cluster cap strictly larger than $5{,}683$ (e.g., `20000`). Expected completion line: `COMPLETE=1 TOTAL=5683 MAX_N=21`:

```bash
cc -O3 -Wall -Wextra -Werror verify/bes8_gen.c -o /tmp/bes8_gen
/tmp/bes8_gen 8 20000 /tmp/c1_repro.txt "1|1" "1|2" "2|2"
diff -u /tmp/c1_repro.txt verify/clusters_C1_5683.txt
```

### 3. Lean 4 Formalization (Exact Scope and Audit)

The Lean 4 package in `lean/` (`BESPi8`, Lean `v4.35.0`, Mathlib `56a00585`) has passed quadruple-kernel verification (`0` warnings with warnings fatal, `0` `sorry`, `0` custom axioms, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- `lake build` (warnings fatal): **PASS** (`34` files, `57,522` lines, `0` warnings)
- `leanchecker --from-export`: **PASS** (`24,190` exported declarations, `0` errors)
- `leanchecker-paranoid --from-export`: **PASS** (`24,190` exported declarations, `0` errors)
- Rust `nanoda_bin`: **PASS** (`24,190` declarations, `0` errors)

**Exact Formalized Scope:** `BESPi8.bes_pi8_upper_bound_from_C1` formally proves that every $n$-vertex $3$-uniform $\mathcal{G}_8^{(3)}$-free hypergraph $E$ satisfying the explicit $5{,}683$-row catalogue hypothesis (`CatalogueHyp C1 E`) satisfies $8|E| \le 3\binom{n}{2}$ (and $16|E| < 3n^2$ for $n \ge 1$), together with all structural lemmas, all $5{,}683$ Phase-1 row certificates, all $62$ tight participating clusters, all $294$ Phase-2 gluing representatives and $1{,}614$ oriented links (with internal-identification impossibility), and all $176$ valid nonzero-weight pair multisets. The general completeness implication from $\mathcal{G}_8^{(3)}$-freeness to membership in the $5{,}683$-element catalogue (proved in the manuscript, checked independently by `verify/audit_closure.c` and `verify/bes8_gen.c`, and matching `arXiv:2610.03323`), the Delcourt–Postle asymptotic reduction, and the Pikhurko–Sun lower bound $\pi(8) \ge 3/16$ remain external to Lean.

To run the static source and certificate audit locally (standard library only):

```bash
cd lean && python3 check_lean.py --static-only
```

## Author Contributions and Use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## License

MIT License. See [LICENSE](LICENSE).
