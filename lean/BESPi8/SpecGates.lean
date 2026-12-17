module

public import BESPi8.C1Verify
public import BESPi8.C2Verify
public import BESPi8.AsymptoticReduction
public import BESPi8.DualBarrier

@[expose] public section

namespace BESPi8.SpecGate
open Finset

def minkowski_sum_avoids_eight : Prop :=
  ∀ (V ι : Type) [DecidableEq V] (G : Graph V), IsG8Free G →
    ∀ (I : Finset ι) (F : ι → Graph V) (u v : V), u ≠ v →
    (∀ i ∈ I, F i ⊆ G) →
    (∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (F i) (F k)) →
    ∀ a : ι → ℕ, (∀ i ∈ I, a i ∈ claimSet (F i) u v) → (∑ i ∈ I, a i) ≠ 8

def two_phase_partition_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V), ∃ Q P, PhaseOne G Q ∧ PhaseTwo G Q P ∧
    ∃ U M : Parts V, U = P ∩ Q ∧ M = P \ Q ∧ P = U ∪ M ∧ Disjoint U M ∧
      ClosedFor R2 U ∧ ∀ X ∈ M, Matched Q X

def global_preservation_r8 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V), Uniform G →
    (∀ A ⊆ G, ∀ B ⊆ G,
      (∀ q : Finset V, q.card = 2 → Claim A q 1 → Claim B q 1 → False) →
      ∀ p j, j ≤ 2 → Claim (A ∪ B) p j → Claim A p j ∨ Claim B p j) ∧
    ∀ Q P, PhaseOne G Q → PhaseTwo G Q P → ClosedFor R8 P

def phase2_no_third_shared_vertex : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V), IsG8Free G →
    ∀ A ⊆ G, ∀ B ⊆ G, Disjoint A B → (verts A).card = A.card + 2 →
    (verts B).card = B.card + 2 → sizeOK (A.card + B.card) →
    ∀ p : Finset V, p.card = 2 → p ⊆ verts A → p ⊆ verts B → verts A ∩ verts B = p

def cert_weight_bounds_valid : Prop :=
  Bounds W1 W2 144 ∧ ((List.range 128).filter unlimited).length = 12

def cert_all_pair_multisets_valid : Prop :=
  PairBound W1 W2 144

def cert_d144_pair_multisets_valid : Prop :=
  PairBound W1 W2 144 ∧ (dfs 3 []).length = 176 ∧ ((dfs 3 []).map cost).max? = some 144

def cert_all_5683_C1_valid : Prop :=
  (C1.length = 5683 ∧ C1.Nodup) ∧ ∀ c ∈ C1,
    Uniform (graphOf c) ∧ IsG8Free (graphOf c) ∧ LocalBound W1 384 (graphOf c) ∧
    ∀ p ∈ (verts (graphOf c)).powersetCard 2, active (mask (graphOf c) p) = true →
      (verts (graphOf c)).card = (graphOf c).card + 2 ∧ c ∈ participants

def cert_all_294_C2_valid : Prop :=
  (C2.length = 294 ∧ C2.Nodup) ∧
    (participants.length = 62 ∧ participants.Nodup ∧
      ∀ c ∈ participants, c ∈ C1 ∧ (verts (graphOf c)).card = (graphOf c).card + 2) ∧
    (∀ c ∈ C2, Uniform (graphOf c) ∧ IsG8Free (graphOf c) ∧ LocalBound W2 384 (graphOf c) ∧
      (verts (graphOf c)).card = (graphOf c).card + 2 ∧ sizeOK (graphOf c).card ∧
      ∀ p ∈ (verts (graphOf c)).powersetCard 2,
        (relabel (collapse p) (graphOf c)).card = (graphOf c).card →
        ¬ IsG8Free (relabel (collapse p) (graphOf c))) ∧
    ∀ (V : Type) [DecidableEq V] (G : Graph V), Uniform G → IsG8Free G →
      ∀ Q, PhaseOne G Q → (∀ F ∈ Q, Occurs C1 F) →
      ∀ X, Matched Q X → Occurs C2 X

def cert_all_C2_valid : Prop :=
  ∀ c ∈ C2, LocalBound W2 384 (graphOf c)

def two_phase_weighting_inequality : Prop :=
  ∀ (w₁ w₂ : ℕ → ℝ) (K D : ℝ), 0 < D → 3 * K = 8 * D →
    (∀ s < 128, 0 ≤ w₂ s ∧ w₂ s ≤ w₁ s ∧ w₁ s ≤ D) →
    (∀ c ∈ C1, LocalBound w₁ K (graphOf c)) →
    (∀ c ∈ C2, LocalBound w₂ K (graphOf c)) →
    PairBound w₁ w₂ D →
    ∀ (n : ℕ) (E : Graph (Fin n)), Uniform E → IsG8Free E → CatalogueHyp C1 E →
      Conclusions n E.card

def bes_pi8_upper_bound_from_C1 : Prop :=
  ∀ (n : ℕ) (E : Graph (Fin n)), Uniform E → IsG8Free E → CatalogueHyp C1 E →
    8 * E.card ≤ 3 * n.choose 2 ∧ (1 ≤ n → 16 * E.card < 3 * n ^ 2)

def bes_pi8_catalogue_coverage : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V), Uniform G → IsG8Free G → CatalogueHyp C1 G

def bes_pi8_finite_upper_bound : Prop :=
  ∀ (n : ℕ) (E : Graph (Fin n)), Uniform E → IsG8Free E →
    8 * E.card ≤ 3 * n.choose 2 ∧ (1 ≤ n → 16 * E.card < 3 * n ^ 2)

def bes_pi8_asymptotic_upper_bound : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ E : Graph (Fin n),
    Uniform E → IsTenEightFree E → (E.card : ℝ) / (n : ℝ) ^ 2 ≤ 3 / 16 + ε) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, (f3_10_8 n : ℝ) / (n : ℝ) ^ 2 ≤ 3 / 16 + ε) ∧
  Filter.limsup (fun n : ℕ => (f3_10_8 n : ℝ) / (n : ℝ) ^ 2) Filter.atTop ≤ 3 / 16

def bes_pi8_limit_of_lower_bound : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 / 16 - ε ≤ (f3_10_8 n : ℝ) / (n : ℝ) ^ 2) →
    Filter.Tendsto (fun n : ℕ => (f3_10_8 n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds (3 / 16))

def one_weight_lp_dual_barrier : Prop :=
  ∀ (w : ℕ → ℝ) (t : ℝ),
    (∀ s < 128, 0 ≤ w s) →
    (∀ c ∈ C1, LocalBound w t (graphOf c)) →
    R8PairBound w 1 →
    5053 * t ≤ 13272

end BESPi8.SpecGate
