# BESPi8 — Full End-to-End Lean 4 Formalization

Formal verification in Lean 4 (`v4.35.0`, Mathlib `56a00585`) of the complete upper-bound proof, catalogue closure, asymptotic reduction, one-weight LP dual barrier, and conditional limit identity for the Brown–Erdős–Sós $(10, 8)$ conjecture:
$$\pi(8) = \lim_{n \to \infty} \frac{f^{(3)}(n; 10, 8)}{n^2} = \frac{3}{16}.$$

All 118 source modules (`106,604` lines) compile under `lake --wfail build BESPi8` with zero warnings, zero `sorry`/`admit`/`native_decide`, zero custom axioms, 17 native Mathlib `rfl` specification gates (`SpecGate`), and 50 audited targets depending exclusively on the standard Lean axioms `[Classical.choice, Quot.sound, propext]`. The exported proof term bundle (`57,577` declarations) is replayed end-to-end by four independent kernels (`lean4 --wfail`, `leanchecker --from-export`, `leanchecker-paranoid --from-export`, and Rust `nanoda_bin`).

## Headline Theorems and Specification Gates

Every headline theorem in `BESPi8/Main.lean` is bound by definitional equality (`rfl`) in `BESPi8/Audit.lean` directly to a native Mathlib proposition containing zero package-local definitions:

### Unconditional End-to-End Theorems (Zero External Hypotheses)
1. **`BESPi8.bes_pi8_catalogue_coverage`** (Proposition 3.2): Every finite 3-uniform $(10, 8)$-free hypergraph $G$ admits a terminal Phase-1 partition whose every cluster is isomorphic to one of the 5,683 explicit catalogue clusters in `C1`, completely eliminating any external search or catalogue-membership premise (`CatalogueHyp C1 G`).
2. **`BESPi8.bes_pi8_finite_upper_bound`** (Theorem 1.2): For every $n \in \mathbb{N}$ and every 3-uniform $\mathcal{G}_8$-free hypergraph $E$ on `Fin n`,
   $$8 |E| \le 3 \binom{n}{2}, \qquad n \ge 1 \Longrightarrow 16 |E| < 3 n^2.$$
3. **`BESPi8.bes_pi8_asymptotic_upper_bound`**: Unconditional proof of $\pi(8) \le 3/16$ via Shangguan's degree-cleaning and greedy $(k, k+2)$-elimination reduction from scratch (with no external reduction premise):
   - $\varepsilon$-$N_0$ upper bound on every 3-uniform $(10, 8)$-free hypergraph on `Fin n`,
   - $\varepsilon$-$N_0$ upper bound on the extremal function $f^{(3)}(n; 10, 8)$, and
   - `Filter.limsup (fun n => (f3_10_8 n : ℝ) / (n : ℝ) ^ 2) Filter.atTop ≤ 3 / 16`.
4. **`BESPi8.one_weight_lp_dual_barrier`** (Section 5.1): Exact proof that any nonnegative one-weight charging scheme on the 5,683 clusters of `C1` respecting all $\mathcal{R}_8$-admissible pair multisets satisfies $5053 \, t \le 13272$ (witnessed by four explicit clusters and eight $\mathcal{R}_8$-admissible multisets, showing $t \le 13272 / 5053 < 8/3$).

### Conditional Limit Corollary (External Lower-Bound Interface)
5. **`BESPi8.bes_pi8_limit_of_lower_bound`** (Theorem 1.1): Combines the unconditional upper bound `bes_pi8_asymptotic_upper_bound` with the externally cited lower bound $\liminf_{n \to \infty} f^{(3)}(n; 10, 8) / n^2 \ge 3/16$ (Pikhurko–Sun, *arXiv:2506.01739*, Theorem 1.2) to conclude
   $$\lim_{n \to \infty} \frac{f^{(3)}(n; 10, 8)}{n^2} = \frac{3}{16}$$
   (`Filter.Tendsto (fun n => (f3_10_8 n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds (3 / 16))`). The external lower-bound theorem is isolated transparently as an explicit hypothesis of the theorem statement, matching the paper's exact dependency boundary.

### Core Structural, Certificate, and Weighting Theorems (12 Original Gates Retained Intact)
- `minkowski_sum_avoids_eight`, `two_phase_partition_exists`, `global_preservation_r8`, `phase2_no_third_shared_vertex`
- `cert_weight_bounds_valid`, `cert_all_pair_multisets_valid`, `cert_d144_pair_multisets_valid`
- `cert_all_5683_C1_valid`, `cert_all_294_C2_valid`, `cert_all_C2_valid`
- `two_phase_weighting_inequality`, `bes_pi8_upper_bound_from_C1`

## Proof Architecture

- **Two-phase decomposition & weighting (`HypergraphCore`, `StructuralLemmas`, `CertCore`, `SubsetTable`, `Relabel`, `RowCheck`, `Gluing`, `C1Shards`, `C1Verify`, `C2Verify`)**: Defines the Phase-1 and Phase-2 merge rules, proves existence and uniqueness of the Phase-1 partition, verifies all 5,683 `C1` clusters (`Shard01..20`), verifies the 294 `C2` representatives across all 1,614 oriented Phase-2 links, and establishes the 176-state pairwise weight cap (`D = 144`) and finite bound from `CatalogueHyp`.
- **In-Lean Catalogue Closure (`BinTree`, `EdgeMaskCheck`, `C1Tree`, `InternalClosure`, `IntShards/IntShard01..20`, `IntVerify`, `ExternalCore`, `OrbTrees/*`, `OrbitReps`, `ExternalClosure`, `OrbShards/OrbShard01..20`, `OrbVerify`, `ExtShards/ExtShard01..24`, `ExtVerify`, `CatalogueClosure`)**:
  - Organizes `C1` into a balanced depth-14 binary tree (`c1Tree`, proved equal to `C1`) with per-row witness proofs for stack-safe verification.
  - Verifies internal vertex-identification closure across all 5,683 rows (`758,227` internal vertex pairs, `140,181` explicit 8-edge 11-vertex witnesses, `2,058` valid internal gluings).
  - Verifies orbit representative completeness across all 40 compatible pair-signature masks (`16,506` orbit representatives, `182,923` 6- and 7-killed roots, `25,656` automorphism-mapped roots).
  - Verifies external gluing closure across all 113 compatible mask pairs (`30,621` unordered orbit pairs / `61,242` oriented gluings), proving by induction on the Phase-1 merge tree that every $\mathcal{G}_8$-free Phase-1 cluster is isomorphic to a row of `C1`.
- **Asymptotic Reduction (`AsymptoticReduction`)**: Formalizes the sparse 2-graph handshaking density bound, single initial high-degree cleaning, and five consecutive greedy elimination passes ($t = 7, 6, 5, 4, 3$) preserving the polynomial invariant $e^5 / v^9$ (since $\frac{3}{16} \cdot 3 \cdot \frac{9}{5} = \frac{81}{80} > 1$), yielding $\limsup f^{(3)}(n; 10, 8)/n^2 \le 3/16$ directly from the unconditional finite bound.
- **One-Weight LP Dual Barrier (`DualBarrier`)**: Proves $5053 \, t \le 13272$ on `C1` from rows `12, 754, 854, 1767` and eight explicit $\mathcal{R}_8$-admissible pair multisets.
- **Specification Gates & Audit (`SpecGates`, `Main`, `Audit`)**: Defines the 17 headline propositions, connects every proof, checks all 17 native `rfl` gates, packages `Audit.verified_bundle`, and prints axioms for all 50 audited targets.

## Reproduction

Run the static source and certificate audit (standard library Python only, with `_refs/clusters_C1_5683.txt` and `_refs/bes8_cert.json` present):

```sh
python3 check_lean.py --static-only
```

With the pinned Lean `v4.35.0` toolchain, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, and the `leanexport`, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` binaries on `PATH`, run the full atomic quadruple-kernel verification:

```sh
python3 check_lean.py --threads 6 \
  --json-out audit_4k_pass/lean_audit_report.json \
  --axioms-out audit_4k_pass/axioms_report.txt \
  --nanoda-out audit_4k_pass/nanoda_report.txt \
  --archive audit_4k_pass/bes_pi8_full_e2e_export.ndjson.gz
```
