module

public import BESPi8.Relabel

@[expose] public section

namespace BESPi8
open Finset

def IsTenEightFree {V : Type} [DecidableEq V] (G : Graph V) : Prop :=
  ∀ S ⊆ G, S.card = 8 → 11 ≤ (verts S).card

open scoped Classical in
noncomputable def f3_10_8 (n : ℕ) : ℕ :=
  (@Finset.filter (Graph (Fin n)) (fun E => Uniform E ∧ IsTenEightFree E)
    (fun _ => Classical.propDecidable _) univ).sup Finset.card

def IsKFree {V : Type} [DecidableEq V] (t : ℕ) (G : Graph V) : Prop :=
  ∀ S ⊆ G, S.card = t → t + 2 ≤ (verts S).card

def degIn {V : Type} [DecidableEq V] (H : Graph V) (v : V) : ℕ :=
  (H.filter (fun e => v ∈ e)).card

private theorem card_filter_split {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [card_filter, card_filter, ← sum_add_distrib]
  have h : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _; by_cases hx : p x <;> simp [hx]
  rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_one]

private theorem sum_degIn_eq {V : Type} [DecidableEq V] (H : Graph V) (U : Finset V)
    (hU : verts H ⊆ U) :
    (∑ v ∈ U, degIn H v) = ∑ e ∈ H, e.card := by
  unfold degIn
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun e he => ?_)
  have heU : e ⊆ U := Subset.trans (subset_biUnion_of_mem id he) hU
  rw [← card_filter]
  congr 1
  ext v
  simp only [mem_filter]
  exact ⟨And.right, fun hv => ⟨heU hv, hv⟩⟩

private theorem two_graph_handshaking {V : Type} [DecidableEq V] {H : Graph V}
    (h2 : ∀ e ∈ H, e.card = 2) :
    (∑ v ∈ verts H, degIn H v) = 2 * H.card := by
  rw [sum_degIn_eq H (verts H) Subset.rfl]
  rw [sum_congr rfl (fun e he => h2 e he), sum_const, smul_eq_mul, mul_comm]

-- If every vertex in verts H has degree ≥ 2, then any closed subset S has |verts S| ≤ |S|.
private theorem closed_sub_verts_le {V : Type} [DecidableEq V] {H S : Graph V}
    (h2 : ∀ e ∈ H, e.card = 2)
    (hdeg : ∀ v ∈ verts H, 2 ≤ degIn H v)
    (hS : S ⊆ H)
    (hclosed : ∀ e ∈ H \ S, Disjoint e (verts S)) :
    (verts S).card ≤ S.card := by
  have hS2 : ∀ e ∈ S, e.card = 2 := fun e he => h2 e (hS he)
  have hsum := two_graph_handshaking hS2
  have hge : 2 * (verts S).card ≤ ∑ v ∈ verts S, degIn S v := by
    calc 2 * (verts S).card
        = ∑ _ ∈ verts S, (2 : ℕ) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ verts S, degIn S v := by
        refine sum_le_sum (fun v hv => ?_)
        have hEq : degIn S v = degIn H v := by
          unfold degIn
          congr 1
          ext e
          simp only [mem_filter]
          constructor
          · exact fun ⟨heS, hve⟩ => ⟨hS heS, hve⟩
          · intro ⟨heH, hve⟩
            refine ⟨?_, hve⟩
            by_contra henotS
            exact disjoint_left.mp (hclosed e (mem_sdiff.mpr ⟨heH, henotS⟩)) hve hv
        rw [hEq]
        exact hdeg v (verts_mono hS hv)
  omega

-- In a 2-graph with min-degree ≥ 2 on verts H, for every k ≤ H.card there is a k-edge
-- subset on at most k + 1 vertices.
private theorem min_deg_two_dense_sub {V : Type} [DecidableEq V] {H : Graph V}
    (h2 : ∀ e ∈ H, e.card = 2)
    (hdeg : ∀ v ∈ verts H, 2 ≤ degIn H v) :
    ∀ k ≤ H.card, ∃ S ⊆ H, S.card = k ∧ (verts S).card ≤ k + 1 := by
  intro k hk
  induction k with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp [verts]⟩
  | succ k ih =>
    obtain ⟨S, hS, hSc, hSv⟩ := ih (Nat.le_of_succ_le hk)
    by_cases htouch : ∃ e ∈ H \ S, ¬ Disjoint e (verts S)
    · obtain ⟨e, he, hnd⟩ := htouch
      obtain ⟨heH, henotS⟩ := mem_sdiff.mp he
      have hinter : 1 ≤ (e ∩ verts S).card := by
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hx1, hx2⟩ := hnd
        exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
      refine ⟨insert e S, insert_subset heH hS, by rw [card_insert_of_notMem henotS, hSc], ?_⟩
      have hvu : verts (insert e S) = e ∪ verts S := by simp [verts]
      rw [hvu]
      have hc := card_union_add_card_inter e (verts S)
      have hce := h2 e heH
      omega
    · push Not at htouch
      have hle := closed_sub_verts_le h2 hdeg hS htouch
      have hdiff_pos : 0 < (H \ S).card := by
        rw [card_sdiff_of_subset hS]; omega
      obtain ⟨e, he⟩ := card_pos.mp hdiff_pos
      obtain ⟨heH, henotS⟩ := mem_sdiff.mp he
      refine ⟨insert e S, insert_subset heH hS, by rw [card_insert_of_notMem henotS, hSc], ?_⟩
      have hvu : verts (insert e S) = e ∪ verts S := by simp [verts]
      rw [hvu]
      have hc := card_union_le e (verts S)
      have hce := h2 e heH
      omega

-- Lemma 8(i) for r = 2 (exact): any 2-graph with |H| ≥ |verts H| and |H| ≥ d
-- contains d edges on at most d + 1 vertices.
theorem two_graph_has_dense_sub {V : Type} [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d)
    (H : Graph V) (h2 : ∀ e ∈ H, e.card = 2)
    (hge_d : d ≤ H.card) (hge_v : (verts H).card ≤ H.card) :
    ∃ S ⊆ H, S.card = d ∧ (verts S).card ≤ d + 1 := by
  induction hm : H.card using Nat.strong_induction_on generalizing H with
  | _ m ih =>
    subst hm
    by_cases heq : H.card = d
    · exact ⟨H, Subset.rfl, heq, by omega⟩
    have hgt : d < H.card := lt_of_le_of_ne hge_d (Ne.symm heq)
    by_cases hstrict : (verts H).card < H.card
    · obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < H.card)
      let H' := H.erase e
      have hsub : H' ⊆ H := erase_subset _ _
      have hc' : H'.card = H.card - 1 := card_erase_of_mem he
      have hv' : (verts H').card ≤ (verts H).card := card_le_card (verts_mono hsub)
      obtain ⟨S, hS, hSc, hSv⟩ :=
        ih H'.card (by omega) H' (fun x hx => h2 x (hsub hx)) (by omega) (by omega) rfl
      exact ⟨S, Subset.trans hS hsub, hSc, hSv⟩
    · by_cases hdeg1 : ∃ v ∈ verts H, degIn H v ≤ 1
      · obtain ⟨v, hv, hdv⟩ := hdeg1
        have hv_ex : ∃ e ∈ H, v ∈ e := mem_biUnion.mp hv
        obtain ⟨e, he, hve⟩ := hv_ex
        let H' := H.erase e
        have hsub : H' ⊆ H := erase_subset _ _
        have hc' : H'.card = H.card - 1 := card_erase_of_mem he
        have hv_not : v ∉ verts H' := by
          intro hvin
          obtain ⟨e', he', hve'⟩ := mem_biUnion.mp hvin
          have he'ne : e' ≠ e := (mem_erase.mp he').1
          have he'H : e' ∈ H := mem_of_mem_erase he'
          have h2e : ({e, e'} : Graph V) ⊆ H.filter (fun x => v ∈ x) :=
            insert_subset (mem_filter.mpr ⟨he, hve⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨he'H, hve'⟩))
          have hcard2 := card_le_card h2e
          rw [card_pair (Ne.symm he'ne)] at hcard2
          change 2 ≤ degIn H v at hcard2
          omega
        have hv'_lt : (verts H').card < (verts H).card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨verts_mono hsub, fun h => hv_not (h ▸ hv)⟩)
        obtain ⟨S, hS, hSc, hSv⟩ :=
          ih H'.card (by omega) H' (fun x hx => h2 x (hsub hx)) (by omega) (by omega) rfl
        exact ⟨S, Subset.trans hS hsub, hSc, hSv⟩
      · push Not at hdeg1
        exact min_deg_two_dense_sub h2 (fun v hv => hdeg1 v hv) d hge_d

theorem two_graph_density_bound {V : Type} [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    {U : Finset V} {H : Graph V} (h2 : ∀ e ∈ H, e.card = 2) (hU : verts H ⊆ U)
    (hfree : ∀ S ⊆ H, S.card = d → d + 2 ≤ (verts S).card)
    (hUd : d ≤ U.card) :
    H.card < U.card := by
  by_contra hge
  push Not at hge
  have hge_d : d ≤ H.card := le_trans hUd hge
  have hge_v : (verts H).card ≤ H.card := le_trans (card_le_card hU) hge
  obtain ⟨S, hS, hSc, hSv⟩ := two_graph_has_dense_sub hd H h2 hge_d hge_v
  have hbad := hfree S hS hSc
  omega

-- Lemma 8(ii) for r = 3, e = 8: every (10,8)-free 3-graph on v ≥ 9 vertices has 3 * |E| ≤ v^2.
theorem ten_eight_free_edge_bound {V : Type} [DecidableEq V] {U : Finset V} {E : Graph V}
    (hu : Uniform E) (hf : IsTenEightFree E) (hU : verts E ⊆ U) (hv : 9 ≤ U.card) :
    3 * E.card ≤ U.card ^ 2 := by
  have hdeg : ∀ v ∈ U, degIn E v < U.card := by
    intro v hvU
    let Ev := E.filter (fun e => v ∈ e)
    let L : Graph V := Ev.image (fun e => e.erase v)
    have hinj : Set.InjOn (fun e : Finset V => e.erase v) (Ev : Set (Finset V)) := by
      intro a ha b hb heq
      dsimp only at heq
      have hva : v ∈ a := (mem_filter.mp (mem_coe.mp ha)).2
      have hvb : v ∈ b := (mem_filter.mp (mem_coe.mp hb)).2
      rw [← insert_erase hva, ← insert_erase hvb, heq]
    have hLcard : L.card = degIn E v := card_image_of_injOn hinj
    have hL2 : ∀ f ∈ L, f.card = 2 := by
      intro f hfL
      obtain ⟨e, he, rfl⟩ := mem_image.mp hfL
      obtain ⟨heE, hve⟩ := mem_filter.mp he
      rw [card_erase_of_mem hve, hu e heE]
    have hLU : verts L ⊆ U.erase v := by
      intro x hx
      obtain ⟨f, hfL, hxf⟩ := mem_biUnion.mp hx
      obtain ⟨e, he, rfl⟩ := mem_image.mp hfL
      obtain ⟨heE, _⟩ := mem_filter.mp he
      obtain ⟨hxv, hxe⟩ := mem_erase.mp hxf
      exact mem_erase.mpr ⟨hxv, hU (mem_biUnion.mpr ⟨e, heE, hxe⟩)⟩
    have hLfree : ∀ T ⊆ L, T.card = 8 → 10 ≤ (verts T).card := by
      intro T hTL hTc
      obtain ⟨S, hSEv, rfl⟩ := subset_image_iff.mp hTL
      have hSE : S ⊆ E := Subset.trans hSEv (filter_subset _ _)
      have hSc : S.card = 8 := by
        rw [card_image_of_injOn (hinj.mono (by exact_mod_cast hSEv))] at hTc
        exact hTc
      have hSv := hf S hSE hSc
      have hsub : verts S ⊆ insert v (verts (S.image (fun e => e.erase v))) := by
        intro x hx
        obtain ⟨e, heS, hxe⟩ := mem_biUnion.mp hx
        by_cases hxv : x = v
        · subst hxv; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_biUnion.mpr ⟨e.erase v, mem_image_of_mem _ heS,
            mem_erase.mpr ⟨hxv, hxe⟩⟩)
      have hle := card_le_card hsub
      have hins := card_insert_le v (verts (S.image (fun e => e.erase v)))
      omega
    have hlt := two_graph_density_bound (d := 8) (by decide) hL2 hLU hLfree
      (by rw [card_erase_of_mem hvU]; omega)
    rw [hLcard, card_erase_of_mem hvU] at hlt
    omega
  have hsum := sum_degIn_eq E U hU
  have h3 : (∑ e ∈ E, e.card) = 3 * E.card := by
    rw [sum_congr rfl (fun e he => hu e he), sum_const, smul_eq_mul, mul_comm]
  rw [h3] at hsum
  have hle : (∑ v ∈ U, degIn E v) ≤ ∑ _ ∈ U, U.card :=
    sum_le_sum (fun v hvU => (hdeg v hvU).le)
  rw [hsum, sum_const, smul_eq_mul, ← pow_two] at hle
  exact hle

-- Lemma 6: Greedy deletion of vertices with degree ≤ 7.
theorem clean_min_deg {V : Type} [DecidableEq V] (U : Finset V) (E : Graph V)
    (hU : verts E ⊆ U) :
    ∃ (U' : Finset V) (E' : Graph V),
      U' ⊆ U ∧ E' ⊆ E ∧ verts E' ⊆ U' ∧
      (∀ v ∈ U', 8 ≤ degIn E' v) ∧
      E.card ≤ E'.card + 7 * U.card := by
  induction hn : U.card using Nat.strong_induction_on generalizing U E with
  | _ n ih =>
    subst hn
    by_cases hlow : ∃ v ∈ U, degIn E v ≤ 7
    · obtain ⟨v, hvU, hdv⟩ := hlow
      let U1 := U.erase v
      let E1 := E.filter (fun e => v ∉ e)
      have hU1_sub : U1 ⊆ U := erase_subset _ _
      have hE1_sub : E1 ⊆ E := filter_subset _ _
      have hE1U1 : verts E1 ⊆ U1 := by
        intro x hx
        obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
        obtain ⟨heE, hvnot⟩ := mem_filter.mp he
        exact mem_erase.mpr ⟨fun h => hvnot (h ▸ hxe), hU (mem_biUnion.mpr ⟨e, heE, hxe⟩)⟩
      have hcard_split : E.card = E1.card + degIn E v := by
        unfold degIn E1
        have := card_filter_split E (fun e => v ∈ e)
        omega
      have hU1c : U1.card < U.card := card_erase_lt_of_mem hvU
      obtain ⟨U', E', h1, h2, h3, h4, h5⟩ := ih U1.card hU1c U1 E1 hE1U1 rfl
      refine ⟨U', E', Subset.trans h1 hU1_sub, Subset.trans h2 hE1_sub, h3, h4, ?_⟩
      have hU1_le : U1.card + 1 = U.card := card_erase_add_one hvU
      omega
    · push Not at hlow
      exact ⟨U, E, Subset.rfl, Subset.rfl, hU, hlow, Nat.le_add_right _ _⟩

-- Lemma 7: Minimum degree ≥ 8 on a (10,8)-free 3-graph rules out 7⁻-configs.
theorem no_seven_minus_of_min_deg_8 {V : Type} [DecidableEq V] {U : Finset V} {E : Graph V}
    (hu : Uniform E) (hf : IsTenEightFree E) (hU : verts E ⊆ U)
    (hdeg : ∀ v ∈ U, 8 ≤ degIn E v) :
    IsKFree 7 E := by
  intro S hS hSc
  by_contra hlt
  have hv_le : (verts S).card ≤ 8 := by omega
  obtain ⟨e0, he0⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨v, hv0⟩ := card_pos.mp (show 0 < e0.card by rw [hu e0 (hS he0)]; decide)
  have hvS : v ∈ verts S := mem_biUnion.mpr ⟨e0, he0, hv0⟩
  have hdv : 8 ≤ degIn E v := hdeg v (hU (verts_mono hS hvS))
  have hex : ∃ e ∈ E, v ∈ e ∧ e ∉ S := by
    by_contra hall
    push Not at hall
    have hsub : E.filter (fun e => v ∈ e) ⊆ S := by
      intro e he
      obtain ⟨heE, hve⟩ := mem_filter.mp he
      exact hall e heE hve
    have := card_le_card hsub
    change degIn E v ≤ S.card at this
    omega
  obtain ⟨e, heE, hve, henotS⟩ := hex
  let S' := insert e S
  have hS'E : S' ⊆ E := insert_subset heE hS
  have hS'c : S'.card = 8 := by rw [card_insert_of_notMem henotS, hSc]
  have hS'v := hf S' hS'E hS'c
  have hvu : verts S' = e ∪ verts S := by simp [S', verts]
  rw [hvu] at hS'v
  have hc := card_union_add_card_inter e (verts S)
  have hinter : 1 ≤ (e ∩ verts S).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hve, hvS⟩⟩
  have hce := hu e heE
  omega

-- Single-step edge count bound when deleting a (t-1)⁻-config X = verts S (3 ≤ t ≤ 7).
private theorem delete_small_config_edges {V : Type} [DecidableEq V] {t : ℕ}
    (ht3 : 3 ≤ t) (ht7 : t ≤ 7)
    {U : Finset V} {E : Graph V} (hu : Uniform E) (hf : IsTenEightFree E)
    (hU : verts E ⊆ U) (hU_ge : 16 ≤ U.card)
    (hhigh : ∀ k, t ≤ k → k ≤ 7 → IsKFree k E)
    {S : Graph V} (hS : S ⊆ E) (hSc : S.card = t - 1) (hSv : (verts S).card ≤ t) :
    let X := verts S
    3 ≤ X.card ∧ X.card ≤ 7 ∧ X ⊆ U ∧
    (E.filter (fun e => ¬ Disjoint e X)).card ≤ U.card + 4 := by
  intro X
  have hXv : X.card ≤ t := hSv
  have hXU : X ⊆ U := Subset.trans (verts_mono hS) hU
  have hX_ge3 : 3 ≤ X.card := by
    obtain ⟨e0, he0⟩ := card_pos.mp (by omega : 0 < S.card)
    have he0_sub : e0 ⊆ X := subset_biUnion_of_mem id he0
    rw [← hu e0 (hS he0)]
    exact card_le_card he0_sub
  have hX_le7 : X.card ≤ 7 := by omega
  refine ⟨hX_ge3, hX_le7, hXU, ?_⟩
  -- Every edge outside S meets X in at most 1 vertex.
  have hno2 : ∀ e ∈ E \ S, (e ∩ X).card ≤ 1 := by
    intro e he
    obtain ⟨heE, henotS⟩ := mem_sdiff.mp he
    by_contra h2
    let S' := insert e S
    have hS'c : S'.card = t := by rw [card_insert_of_notMem henotS, hSc]; omega
    have hS'v := hhigh t le_rfl ht7 S' (insert_subset heE hS) hS'c
    have hvu : verts S' = e ∪ X := by simp [S', X, verts]
    rw [hvu] at hS'v
    have hc := card_union_add_card_inter e X
    have hce := hu e heE
    omega
  let F1 := (E \ S).filter (fun e => ¬ Disjoint e X)
  have hsplit : E.filter (fun e => ¬ Disjoint e X) ⊆ S ∪ F1 := by
    intro e he
    obtain ⟨heE, hnd⟩ := mem_filter.mp he
    by_cases heS : e ∈ S
    · exact mem_union_left _ heS
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨heE, heS⟩, hnd⟩)
  -- The projection e ↦ e \ X maps F1 injectively to a 2-uniform graph H on U \ X.
  have hF1_inter1 : ∀ e ∈ F1, (e ∩ X).card = 1 := by
    intro e he
    obtain ⟨heES, hnd⟩ := mem_filter.mp he
    have hle := hno2 e heES
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hx1, hx2⟩ := hnd
    have hge : 1 ≤ (e ∩ X).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
    omega
  have hF1_inj : Set.InjOn (fun e : Finset V => e \ X) (F1 : Set (Finset V)) := by
    intro e1 he1 e2 he2 heq
    dsimp only at heq
    by_contra hne
    obtain ⟨he1ES, _⟩ := mem_filter.mp (mem_coe.mp he1)
    obtain ⟨he2ES, _⟩ := mem_filter.mp (mem_coe.mp he2)
    obtain ⟨he1E, he1notS⟩ := mem_sdiff.mp he1ES
    obtain ⟨he2E, he2notS⟩ := mem_sdiff.mp he2ES
    let S' := insert e1 (insert e2 S)
    have hS'E : S' ⊆ E := insert_subset he1E (insert_subset he2E hS)
    have hS'c : S'.card = t + 1 := by
      rw [card_insert_of_notMem (by simp [hne, he1notS]), card_insert_of_notMem he2notS, hSc]
      omega
    have hS'v_sub : verts S' ⊆ X ∪ (e1 \ X) := by
      intro z hz
      rw [show verts S' = e1 ∪ (e2 ∪ X) by simp [S', X, verts]] at hz
      by_cases hzX : z ∈ X
      · exact mem_union_left _ hzX
      · rcases mem_union.mp hz with hz1 | hz2
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hz1, hzX⟩)
        · rcases mem_union.mp hz2 with hz2' | hzX'
          · exact mem_union_right _ (heq ▸ mem_sdiff.mpr ⟨hz2', hzX⟩)
          · exact (hzX hzX').elim
    have he1s_card : (e1 \ X).card = 2 := by
      have h1 := card_sdiff_add_card_inter e1 X
      have h2 := hF1_inter1 e1 he1
      have h3 := hu e1 he1E
      omega
    have hS'v_le : (verts S').card ≤ t + 2 := by
      have h1 := card_le_card hS'v_sub
      have h2 := card_union_le X (e1 \ X)
      omega
    by_cases ht_eq7 : t = 7
    · subst ht_eq7
      have hbad := hf S' hS'E hS'c
      omega
    · have hbad := hhigh (t + 1) (by omega) (by omega) S' hS'E hS'c
      omega
  let H : Graph V := F1.image (fun e => e \ X)
  have hHcard : H.card = F1.card := card_image_of_injOn hF1_inj
  have hH2 : ∀ f ∈ H, f.card = 2 := by
    intro f hfH
    obtain ⟨e, he, rfl⟩ := mem_image.mp hfH
    have heE : e ∈ E := (mem_sdiff.mp (mem_filter.mp he).1).1
    have h1 := card_sdiff_add_card_inter e X
    have h2 := hF1_inter1 e he
    have h3 := hu e heE
    omega
  have hHU : verts H ⊆ U \ X := by
    intro z hz
    obtain ⟨f, hfH, hzf⟩ := mem_biUnion.mp hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hfH
    have heE : e ∈ E := (mem_sdiff.mp (mem_filter.mp he).1).1
    obtain ⟨hze, hznotX⟩ := mem_sdiff.mp hzf
    exact mem_sdiff.mpr ⟨hU (mem_biUnion.mpr ⟨e, heE, hze⟩), hznotX⟩
  have hHfree : ∀ T ⊆ H, T.card = 9 - t → (9 - t) + 2 ≤ (verts T).card := by
    intro T hTH hTc
    obtain ⟨F', hF'F1, rfl⟩ := subset_image_iff.mp hTH
    have hF'c : F'.card = 9 - t := by
      rw [card_image_of_injOn (hF1_inj.mono (by exact_mod_cast hF'F1))] at hTc
      exact hTc
    have hF'E : F' ⊆ E := fun e he => (mem_sdiff.mp (mem_filter.mp (hF'F1 he)).1).1
    have hdis : Disjoint S F' := disjoint_right.mpr fun e he =>
      (mem_sdiff.mp (mem_filter.mp (hF'F1 he)).1).2
    let S' := S ∪ F'
    have hS'E : S' ⊆ E := union_subset hS hF'E
    have hS'c : S'.card = 8 := by rw [card_union_of_disjoint hdis, hSc, hF'c]; omega
    have hS'v := hf S' hS'E hS'c
    have hsub : verts S' ⊆ X ∪ verts (F'.image (fun e => e \ X)) := by
      intro z hz
      rw [verts_union] at hz
      rcases mem_union.mp hz with hzS | hzF'
      · exact mem_union_left _ hzS
      · by_cases hzX : z ∈ X
        · exact mem_union_left _ hzX
        · obtain ⟨e, heF', hze⟩ := mem_biUnion.mp hzF'
          exact mem_union_right _ (mem_biUnion.mpr ⟨e \ X, mem_image_of_mem _ heF',
            mem_sdiff.mpr ⟨hze, hzX⟩⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le X (verts (F'.image (fun e => e \ X)))
    omega
  have hUX_card : (U \ X).card = U.card - X.card := card_sdiff_of_subset hXU
  have hHlt : H.card < (U \ X).card :=
    two_graph_density_bound (d := 9 - t) (by omega) hH2 hHU hHfree (by omega)
  have hle := card_le_card hsplit
  have hu_le := card_union_le S F1
  omega

-- Algebraic polynomial invariant for one deletion step: preserves e / v^2 ≥ c AND e^5 / v^9!
private theorem poly_step_invariant {v k e de : ℝ}
    (hv : 6000 ≤ v) (hk3 : 3 ≤ k) (hk7 : k ≤ 7)
    (he_lo : (3 / 16 : ℝ) * v ^ 2 ≤ e) (he_hi : 3 * e ≤ v ^ 2)
    (_hde_lo : 0 ≤ de) (hde_hi : de ≤ v + 4) :
    0 < v - k ∧ 0 ≤ e - de ∧
    (e - de) * v ^ 2 ≥ e * (v - k) ^ 2 ∧
    (e - de) ^ 5 * v ^ 9 ≥ e ^ 5 * (v - k) ^ 9 := by
  have hv_pos : 0 < v := by linarith
  have hvk_pos : 0 < v - k := by linarith
  have hde_le_e : de ≤ e := by nlinarith
  have he_pos : 0 < e := by nlinarith
  have h1 : (e - de) * v ^ 2 ≥ e * (v - k) ^ 2 := by
    have hke : 2 * k * e * v ≥ (9 / 8 : ℝ) * v ^ 3 := by
      have hk_e : 6 * ((3 / 16 : ℝ) * v ^ 2) ≤ 2 * k * e := by nlinarith
      nlinarith
    have hk2e : k ^ 2 * e ≤ (49 / 3 : ℝ) * v ^ 2 := by
      have hk2 : k ^ 2 ≤ 49 := by nlinarith
      have he3 : e ≤ v ^ 2 / 3 := by linarith
      nlinarith
    have hdev : de * v ^ 2 ≤ (v + 4) * v ^ 2 := by nlinarith
    have hpos_diff : (9 / 8 : ℝ) * v ^ 3 - (49 / 3 : ℝ) * v ^ 2 - (v + 4) * v ^ 2 ≥ 0 := by nlinarith
    nlinarith
  -- (v - k)^9 ≤ v^9 - 9*k*v^8 + 36*k^2*v^7
  have hv9 : (v - k) ^ 9 ≤ v ^ 9 - 9 * k * v ^ 8 + 36 * k ^ 2 * v ^ 7 := by
    have hx : 0 ≤ k / v := by positivity
    have hx1 : k / v ≤ 1 / 100 := by
      rw [div_le_iff₀ hv_pos]; linarith
    have hpoly : (1 - k / v) ^ 9 ≤ 1 - 9 * (k / v) + 36 * (k / v) ^ 2 := by
      set x := k / v
      have hdiff : (1 - 9 * x + 36 * x ^ 2) - (1 - x) ^ 9 =
          x ^ 3 * (84 - 126 * x) + x ^ 5 * (126 - 84 * x) + x ^ 7 * (36 - 9 * x) + x ^ 9 := by
        ring
      have hnonneg : 0 ≤ x ^ 3 * (84 - 126 * x) + x ^ 5 * (126 - 84 * x) +
          x ^ 7 * (36 - 9 * x) + x ^ 9 := by
        have h1' : 0 ≤ 84 - 126 * x := by linarith
        have h2' : 0 ≤ 126 - 84 * x := by linarith
        have h3' : 0 ≤ 36 - 9 * x := by linarith
        positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (pow_nonneg hv_pos.le 9)
    have hlhs : (1 - k / v) ^ 9 * v ^ 9 = (v - k) ^ 9 := by
      rw [← mul_pow]; congr 1; field_simp
    have hrhs : (1 - 9 * (k / v) + 36 * (k / v) ^ 2) * v ^ 9 =
        v ^ 9 - 9 * k * v ^ 8 + 36 * k ^ 2 * v ^ 7 := by
      field_simp
    linarith
  -- (e - de)^5 ≥ e^5 - 5 * de * e^4  (Bernoulli)
  have he5 : (e - de) ^ 5 ≥ e ^ 5 - 5 * de * e ^ 4 := by
    have hbern : 1 - 5 * (de / e) ≤ (1 - de / e) ^ 5 := by
      have h0 : (-2 : ℝ) ≤ -(de / e) := by
        have : de / e ≤ 1 := (div_le_one he_pos).mpr hde_le_e
        linarith
      have hb := one_add_mul_le_pow h0 5
      simpa [sub_eq_add_neg, mul_neg] using hb
    have hmul := mul_le_mul_of_nonneg_right hbern (pow_nonneg he_pos.le 5)
    have hlhs : (1 - 5 * (de / e)) * e ^ 5 = e ^ 5 - 5 * de * e ^ 4 := by
      field_simp
    have hrhs : (1 - de / e) ^ 5 * e ^ 5 = (e - de) ^ 5 := by
      rw [← mul_pow]; congr 1; field_simp
    linarith
  have hmain : 5 * de * v ^ 2 ≤ e * (9 * k * v - 36 * k ^ 2) := by
    have hk_bound : 27 * v - 1764 ≤ 9 * k * v - 36 * k ^ 2 := by nlinarith
    have h1' : (3 / 16 : ℝ) * v ^ 2 * (27 * v - 1764) ≤ e * (9 * k * v - 36 * k ^ 2) := by
      have hpos' : 0 ≤ 27 * v - 1764 := by linarith
      nlinarith
    have h2' : 5 * de * v ^ 2 ≤ 5 * (v + 4) * v ^ 2 := by nlinarith
    have h3' : 5 * (v + 4) * v ^ 2 ≤ (3 / 16 : ℝ) * v ^ 2 * (27 * v - 1764) := by nlinarith
    linarith
  have hpow : (e - de) ^ 5 * v ^ 9 ≥ e ^ 5 * (v - k) ^ 9 := by
    have hA : (e ^ 5 - 5 * de * e ^ 4) * v ^ 9 ≤ (e - de) ^ 5 * v ^ 9 :=
      mul_le_mul_of_nonneg_right he5 (pow_nonneg hv_pos.le 9)
    have hB : e ^ 5 * (v - k) ^ 9 ≤ e ^ 5 * (v ^ 9 - 9 * k * v ^ 8 + 36 * k ^ 2 * v ^ 7) :=
      mul_le_mul_of_nonneg_left hv9 (pow_nonneg he_pos.le 5)
    have hC : e ^ 5 * (v ^ 9 - 9 * k * v ^ 8 + 36 * k ^ 2 * v ^ 7) ≤
        (e ^ 5 - 5 * de * e ^ 4) * v ^ 9 := by
      have hfac : (e ^ 5 - 5 * de * e ^ 4) * v ^ 9 -
          e ^ 5 * (v ^ 9 - 9 * k * v ^ 8 + 36 * k ^ 2 * v ^ 7) =
          e ^ 4 * v ^ 7 * (e * (9 * k * v - 36 * k ^ 2) - 5 * de * v ^ 2) := by ring
      have hev_nn : 0 ≤ e ^ 4 * v ^ 7 := by positivity
      have hdiff_nn : 0 ≤ e * (9 * k * v - 36 * k ^ 2) - 5 * de * v ^ 2 := by linarith
      nlinarith
    linarith
  exact ⟨hvk_pos, by linarith, h1, hpow⟩

private theorem ratio_18_of_poly {u0 u1 e0 e1 : ℝ}
    (hu0 : 0 < u0) (hu1 : 0 < u1) (he1_nn : 0 ≤ e1)
    (he0_lo : (3 / 16 : ℝ) * u0 ^ 2 ≤ e0)
    (he1_hi : 3 * e1 ≤ u1 ^ 2)
    (hpoly : e0 ^ 5 * u1 ^ 9 ≤ e1 ^ 5 * u0 ^ 9) :
    u0 ≤ 18 * u1 := by
  have hE1_hi_r : e1 ≤ u1 ^ 2 / 3 := by linarith
  have hL : ((3 / 16 : ℝ) * u0 ^ 2) ^ 5 * u1 ^ 9 ≤ e0 ^ 5 * u1 ^ 9 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he0_lo 5) (by positivity)
  have hR : e1 ^ 5 * u0 ^ 9 ≤ (u1 ^ 2 / 3) ^ 5 * u0 ^ 9 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he1_nn hE1_hi_r 5) (by positivity)
  have hcomb : ((3 / 16 : ℝ) * u0 ^ 2) ^ 5 * u1 ^ 9 ≤ (u1 ^ 2 / 3) ^ 5 * u0 ^ 9 :=
    le_trans (le_trans hL hpoly) hR
  have hfac : (0 : ℝ) < u0 ^ 9 * u1 ^ 9 := by positivity
  have hrewL : ((3 / 16 : ℝ) * u0 ^ 2) ^ 5 * u1 ^ 9 =
      (u0 ^ 9 * u1 ^ 9) * ((3 / 16 : ℝ) ^ 5 * u0) := by ring
  have hrewR : (u1 ^ 2 / 3) ^ 5 * u0 ^ 9 =
      (u0 ^ 9 * u1 ^ 9) * ((1 / 3 : ℝ) ^ 5 * u1) := by ring
  rw [hrewL, hrewR] at hcomb
  have hsimp : (3 / 16 : ℝ) ^ 5 * u0 ≤ (1 / 3 : ℝ) ^ 5 * u1 :=
    le_of_mul_le_mul_left hcomb hfac
  have hc18 : (1 / 3 : ℝ) ^ 5 ≤ 18 * (3 / 16 : ℝ) ^ 5 := by norm_num
  have hmul : (3 / 16 : ℝ) ^ 5 * u0 ≤ (3 / 16 : ℝ) ^ 5 * (18 * u1) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul (by norm_num : (0 : ℝ) < (3 / 16 : ℝ) ^ 5)

-- Eliminate all (t-1)⁻-configs (3 ≤ t ≤ 7), preserving density ≥ c and v' ≥ v / 18!
theorem elim_step {V : Type} [DecidableEq V] {t : ℕ} (ht3 : 3 ≤ t) (ht7 : t ≤ 7)
    {c : ℝ} (hc : 3 / 16 ≤ c)
    (U0 : Finset V) (E0 : Graph V)
    (hu : Uniform E0) (hf : IsTenEightFree E0) (hU : verts E0 ⊆ U0)
    (hhigh : ∀ k, t ≤ k → k ≤ 7 → IsKFree k E0)
    (hv0 : 108000 ≤ U0.card)
    (hdens0 : c * (U0.card : ℝ) ^ 2 ≤ (E0.card : ℝ)) :
    ∃ (U' : Finset V) (E' : Graph V),
      U' ⊆ U0 ∧ E' ⊆ E0 ∧ verts E' ⊆ U' ∧
      (∀ k, t - 1 ≤ k → k ≤ 7 → IsKFree k E') ∧
      U0.card ≤ 18 * U'.card ∧
      c * (U'.card : ℝ) ^ 2 ≤ (E'.card : ℝ) := by
  have haux : ∀ (n : ℕ) (U : Finset V) (E : Graph V),
      U.card = n →
      U ⊆ U0 → E ⊆ E0 → verts E ⊆ U →
      6000 ≤ U.card →
      U0.card ≤ 18 * U.card →
      c * (U.card : ℝ) ^ 2 ≤ (E.card : ℝ) →
      (E0.card : ℝ) ^ 5 * (U.card : ℝ) ^ 9 ≤ (E.card : ℝ) ^ 5 * (U0.card : ℝ) ^ 9 →
      ∃ (U' : Finset V) (E' : Graph V),
        U' ⊆ U0 ∧ E' ⊆ E0 ∧ verts E' ⊆ U' ∧
        (∀ k, t - 1 ≤ k → k ≤ 7 → IsKFree k E') ∧
        U0.card ≤ 18 * U'.card ∧
        c * (U'.card : ℝ) ^ 2 ≤ (E'.card : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro U E hUn hUU0 hEE0 hEU hU6000 hU18 hdens hpoly
      have huE : Uniform E := fun e he => hu e (hEE0 he)
      have hfE : IsTenEightFree E := fun S hS => hf S (Subset.trans hS hEE0)
      have hhighE : ∀ k, t ≤ k → k ≤ 7 → IsKFree k E :=
        fun k hk1 hk2 S hS => hhigh k hk1 hk2 S (Subset.trans hS hEE0)
      by_cases hfree : IsKFree (t - 1) E
      · refine ⟨U, E, hUU0, hEE0, hEU, ?_, hU18, hdens⟩
        intro k hk1 hk2
        by_cases heq : k = t - 1
        · subst heq; exact hfree
        · exact hhighE k (by omega) hk2
      · unfold IsKFree at hfree
        push Not at hfree
        obtain ⟨S, hSE, hSc, hSv_lt⟩ := hfree
        have hSv : (verts S).card ≤ t := by omega
        obtain ⟨hX3, hX7, hXU, hdel_le⟩ :=
          delete_small_config_edges ht3 ht7 huE hfE hEU (by omega) hhighE hSE hSc hSv
        let X := verts S
        have hX3' : 3 ≤ X.card := hX3
        have hX7' : X.card ≤ 7 := hX7
        let U1 := U \ X
        let E1 := E.filter (fun e => Disjoint e X)
        have hU1_sub : U1 ⊆ U := sdiff_subset
        have hE1_sub : E1 ⊆ E := filter_subset _ _
        have hE1U1 : verts E1 ⊆ U1 := by
          intro z hz
          obtain ⟨e, he, hze⟩ := mem_biUnion.mp hz
          obtain ⟨heE, hdis⟩ := mem_filter.mp he
          exact mem_sdiff.mpr ⟨hEU (mem_biUnion.mpr ⟨e, heE, hze⟩),
            fun hzX => disjoint_left.mp hdis hze hzX⟩
        have hU1c : U1.card = U.card - X.card := card_sdiff_of_subset hXU
        have hE_split : E1.card + (E.filter (fun e => ¬ Disjoint e X)).card = E.card :=
          card_filter_split E (fun e => Disjoint e X)
        let de := (E.filter (fun e => ¬ Disjoint e X)).card
        have hde_le_E : de ≤ E.card := by omega
        have hE1c : E1.card = E.card - de := by omega
        have hE_hi : 3 * E.card ≤ U.card ^ 2 := ten_eight_free_edge_bound huE hfE hEU (by omega)
        have hstep := poly_step_invariant
          (v := (U.card : ℝ)) (k := (X.card : ℝ)) (e := (E.card : ℝ)) (de := (de : ℝ))
          (by exact_mod_cast hU6000) (by exact_mod_cast hX3') (by exact_mod_cast hX7')
          (by nlinarith) (by exact_mod_cast hE_hi) (Nat.cast_nonneg _)
          (by exact_mod_cast hdel_le)
        have hU1_r : (U1.card : ℝ) = (U.card : ℝ) - (X.card : ℝ) := by
          rw [hU1c, Nat.cast_sub (card_le_card hXU)]
        have hE1_r : (E1.card : ℝ) = (E.card : ℝ) - (de : ℝ) := by
          rw [hE1c, Nat.cast_sub hde_le_E]
        have hdens1 : c * (U1.card : ℝ) ^ 2 ≤ (E1.card : ℝ) := by
          rw [hU1_r, hE1_r]
          have hUr_pos : (0 : ℝ) < (U.card : ℝ) ^ 2 := by
            have : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
            positivity
          nlinarith [hstep.2.2.1]
        have hpoly1 : (E0.card : ℝ) ^ 5 * (U1.card : ℝ) ^ 9 ≤ (E1.card : ℝ) ^ 5 * (U0.card : ℝ) ^ 9 := by
          rw [hU1_r, hE1_r]
          have hUr9 : (0 : ℝ) < (U.card : ℝ) ^ 9 := by
            have : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
            positivity
          have hU0_nn : (0 : ℝ) ≤ (U0.card : ℝ) ^ 9 := by positivity
          have hU1_nn : (0 : ℝ) ≤ ((U.card : ℝ) - (X.card : ℝ)) ^ 9 := pow_nonneg hstep.1.le 9
          have hA : (E0.card : ℝ) ^ 5 * ((U.card : ℝ) - (X.card : ℝ)) ^ 9 * (U.card : ℝ) ^ 9 ≤
              (E.card : ℝ) ^ 5 * (U0.card : ℝ) ^ 9 * ((U.card : ℝ) - (X.card : ℝ)) ^ 9 := by
            have := mul_le_mul_of_nonneg_right hpoly hU1_nn
            linarith
          have hB : (E.card : ℝ) ^ 5 * ((U.card : ℝ) - (X.card : ℝ)) ^ 9 * (U0.card : ℝ) ^ 9 ≤
              ((E.card : ℝ) - (de : ℝ)) ^ 5 * (U.card : ℝ) ^ 9 * (U0.card : ℝ) ^ 9 := by
            have := mul_le_mul_of_nonneg_right hstep.2.2.2 hU0_nn
            linarith
          have hC : (E0.card : ℝ) ^ 5 * ((U.card : ℝ) - (X.card : ℝ)) ^ 9 * (U.card : ℝ) ^ 9 ≤
              ((E.card : ℝ) - (de : ℝ)) ^ 5 * (U0.card : ℝ) ^ 9 * (U.card : ℝ) ^ 9 := by
            linarith
          exact le_of_mul_le_mul_right hC hUr9
        have hU1_ge9 : 9 ≤ U1.card := by omega
        have hE1_hi : 3 * E1.card ≤ U1.card ^ 2 :=
          ten_eight_free_edge_bound (fun e he => huE e (hE1_sub he))
            (fun T hT => hfE T (Subset.trans hT hE1_sub)) hE1U1 hU1_ge9
        have hU1_18 : U0.card ≤ 18 * U1.card := by
          have hreal : (U0.card : ℝ) ≤ 18 * (U1.card : ℝ) :=
            ratio_18_of_poly
              (by exact_mod_cast (by omega : 0 < U0.card))
              (by exact_mod_cast (by omega : 0 < U1.card))
              (Nat.cast_nonneg _)
              (by nlinarith)
              (by exact_mod_cast hE1_hi)
              hpoly1
          exact_mod_cast hreal
        have hU1_6000 : 6000 ≤ U1.card := by omega
        exact ih U1.card (by omega) U1 E1 rfl
          (Subset.trans hU1_sub hUU0) (Subset.trans hE1_sub hEE0) hE1U1
          hU1_6000 hU1_18 hdens1 hpoly1
  exact haux U0.card U0 E0 rfl Subset.rfl Subset.rfl hU (by omega) (by omega) hdens0 le_rfl

-- Reindex a 3-graph supported on U ⊆ Fin n onto Fin U.card preserving Uniform, IsG8Free, and card.
private theorem reindex_graph {V : Type} [DecidableEq V] {U : Finset V} {E : Graph V}
    (hu : Uniform E) (hf : IsG8Free E) (hU : verts E ⊆ U) :
    ∃ F : Graph (Fin U.card), Uniform F ∧ IsG8Free F ∧ F.card = E.card := by
  let eEquiv : U ≃ Fin U.card := U.equivFin
  by_cases hU0 : U.card = 0
  · have hUemp : U = ∅ := card_eq_zero.mp hU0
    have hEemp : E = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hne
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < e.card by rw [hu e he]; decide)
      have := hU (mem_biUnion.mpr ⟨e, he, hx⟩)
      rw [hUemp] at this; exact notMem_empty _ this
    refine ⟨∅, by simp [Uniform], ⟨by simp, by simp⟩, by simp [hEemp]⟩
  · have hpos : 0 < U.card := Nat.pos_of_ne_zero hU0
    let f : V → Fin U.card := fun v => if hv : v ∈ U then eEquiv ⟨v, hv⟩ else ⟨0, hpos⟩
    have hf_inj : Set.InjOn f (U : Set V) := by
      intro a ha b hb hab
      simp only [f, mem_coe.mp ha, mem_coe.mp hb, ↓reduceDIte] at hab
      have := eEquiv.injective hab
      exact congrArg Subtype.val this
    have hf_edge_inj : Set.InjOn (Finset.image f) (E : Set (Finset V)) := by
      intro a ha b hb hab
      exact (image_eq_image_iff_of_injOn hf_inj
        (Subset.trans (subset_biUnion_of_mem id ha) hU)
        (Subset.trans (subset_biUnion_of_mem id hb) hU)).mp hab
    let F : Graph (Fin U.card) := E.image (Finset.image f)
    refine ⟨F, ?_, ?_, card_image_of_injOn hf_edge_inj⟩
    · intro x hx
      obtain ⟨e, he, rfl⟩ := mem_image.mp hx
      rw [card_image_of_injOn (hf_inj.mono (by exact_mod_cast Subset.trans (subset_biUnion_of_mem id he) hU))]
      exact hu e he
    · constructor
      · intro T hTF h2 h7
        obtain ⟨S, hSE, rfl⟩ := subset_image_iff.mp hTF
        have hSc : (S.image (Finset.image f)).card = S.card :=
          card_image_of_injOn (hf_edge_inj.mono (by exact_mod_cast hSE))
        have hSv : (verts (S.image (Finset.image f))).card = (verts S).card := by
          have : verts (S.image (Finset.image f)) = (verts S).image f := by
            simp only [verts, image_biUnion, biUnion_image, id_eq]
          rw [this]
          exact card_image_of_injOn (hf_inj.mono (by exact_mod_cast Subset.trans (verts_mono hSE) hU))
        rw [hSc, hSv]
        exact hf.1 S hSE (by omega) (by omega)
      · intro T hTF h8
        obtain ⟨S, hSE, rfl⟩ := subset_image_iff.mp hTF
        have hSc : (S.image (Finset.image f)).card = S.card :=
          card_image_of_injOn (hf_edge_inj.mono (by exact_mod_cast hSE))
        have hSv : (verts (S.image (Finset.image f))).card = (verts S).card := by
          have : verts (S.image (Finset.image f)) = (verts S).image f := by
            simp only [verts, image_biUnion, biUnion_image, id_eq]
          rw [this]
          exact card_image_of_injOn (hf_inj.mono (by exact_mod_cast Subset.trans (verts_mono hSE) hU))
        rw [hSv]
        exact hf.2 S hSE (by omega)

-- Full unconditional asymptotic reduction from (10,8)-free to G_8-free (Shangguan Lemmas 6–10).
theorem asymptotic_upper_bound_of_finite
    (hfin : ∀ (m : ℕ) (F : Graph (Fin m)), Uniform F → IsG8Free F → 1 ≤ m → 16 * F.card < 3 * m ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ E : Graph (Fin n),
      Uniform E → IsTenEightFree E → (E.card : ℝ) / (n : ℝ) ^ 2 ≤ 3 / 16 + ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (14 / ε)
  let N₀ := max (M + 1) 20000000000
  refine ⟨N₀, fun n hn E hu hf => ?_⟩
  by_contra hgt
  push Not at hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hE0 : (3 / 16 + ε) * (n : ℝ) ^ 2 < (E.card : ℝ) := (lt_div_iff₀ (by positivity)).mp hgt
  -- Phase 0: clean to min degree ≥ 8, getting IsKFree 7.
  obtain ⟨U7, E7, hU7_sub, hE7_sub, hE7U7, hdeg7, hloss⟩ :=
    clean_min_deg (univ : Finset (Fin n)) E (fun _ _ => mem_univ _)
  have hU_card : (univ : Finset (Fin n)).card = n := card_fin n
  rw [hU_card] at hloss
  have hu7 : Uniform E7 := fun e he => hu e (hE7_sub he)
  have hf7 : IsTenEightFree E7 := fun S hS => hf S (Subset.trans hS hE7_sub)
  have hK7 : IsKFree 7 E7 := no_seven_minus_of_min_deg_8 hu7 hf7 hE7U7 hdeg7
  -- Bound E7.card ≥ (3/16 + ε/2) * n^2 ≥ (3/16 + ε/2) * U7.card^2.
  have h7n : (7 : ℝ) * (n : ℝ) < (ε / 2) * (n : ℝ) ^ 2 := by
    have hMn : (M : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : M < n)
    have h14 : 14 / ε < (n : ℝ) := lt_trans hM hMn
    have h14' : 14 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h14
    nlinarith
  have hE7_n : (3 / 16 + ε / 2) * (n : ℝ) ^ 2 < (E7.card : ℝ) := by
    have hloss_r : (E.card : ℝ) ≤ (E7.card : ℝ) + 7 * (n : ℝ) := by exact_mod_cast hloss
    linarith
  have hU7_le_n : U7.card ≤ n := by
    have := card_le_card hU7_sub
    rwa [hU_card] at this
  have hdens7 : (3 / 16 + ε / 2) * (U7.card : ℝ) ^ 2 ≤ (E7.card : ℝ) := by
    have h1 : (U7.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hU7_le_n
    have h2 : (U7.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have h3 : (0 : ℝ) ≤ 3 / 16 + ε / 2 := by linarith
    nlinarith
  -- Show 3 * n ≤ 4 * U7.card (so U7.card ≥ 300,000,000 ≥ 18^4 * 108,000).
  have hU7_ge9 : 9 ≤ U7.card := by
    by_contra hlt
    have hE7_le : E7.card ≤ 2 ^ 8 := by
      have hsub : E7 ⊆ U7.powerset := fun e he => mem_powerset.mpr (Subset.trans (subset_biUnion_of_mem id he) hE7U7)
      exact le_trans ((card_le_card hsub).trans_eq (card_powerset U7)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hE7_r : (E7.card : ℝ) ≤ 256 := by exact_mod_cast hE7_le
    have hn_r : (20000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20000000000 ≤ n)
    nlinarith
  have hE7_hi : 3 * E7.card ≤ U7.card ^ 2 := ten_eight_free_edge_bound hu7 hf7 hE7U7 hU7_ge9
  have hU7_big : 3 * n ≤ 4 * U7.card := by
    have h1 : (3 : ℝ) * (E7.card : ℝ) ≤ (U7.card : ℝ) ^ 2 := by exact_mod_cast hE7_hi
    have h2 : (9 / 16 : ℝ) * (n : ℝ) ^ 2 ≤ (U7.card : ℝ) ^ 2 := by nlinarith
    have h3 : (3 : ℝ) * (n : ℝ) ≤ 4 * (U7.card : ℝ) := by nlinarith
    exact_mod_cast h3
  set c := 3 / 16 + ε / 2
  have hc : 3 / 16 ≤ c := by dsimp only [c]; linarith
  -- Five consecutive eliminations: t = 7, 6, 5, 4, 3!
  obtain ⟨U6, E6, _, hE67, hE6U6, hK6, h18_6, hdens6⟩ :=
    elim_step (t := 7) (by decide) (by decide) hc U7 E7 hu7 hf7 hE7U7
      (fun k hk1 hk2 => (show k = 7 by omega) ▸ hK7) (by omega) hdens7
  have hu6 : Uniform E6 := fun e he => hu7 e (hE67 he)
  have hf6 : IsTenEightFree E6 := fun S hS => hf7 S (Subset.trans hS hE67)
  obtain ⟨U5, E5, _, hE56, hE5U5, hK5, h18_5, hdens5⟩ :=
    elim_step (t := 6) (by decide) (by decide) hc U6 E6 hu6 hf6 hE6U6 hK6 (by omega) hdens6
  have hu5 : Uniform E5 := fun e he => hu6 e (hE56 he)
  have hf5 : IsTenEightFree E5 := fun S hS => hf6 S (Subset.trans hS hE56)
  obtain ⟨U4, E4, _, hE45, hE4U4, hK4, h18_4, hdens4⟩ :=
    elim_step (t := 5) (by decide) (by decide) hc U5 E5 hu5 hf5 hE5U5 hK5 (by omega) hdens5
  have hu4 : Uniform E4 := fun e he => hu5 e (hE45 he)
  have hf4 : IsTenEightFree E4 := fun S hS => hf5 S (Subset.trans hS hE45)
  obtain ⟨U3, E3, _, hE34, hE3U3, hK3, h18_3, hdens3⟩ :=
    elim_step (t := 4) (by decide) (by decide) hc U4 E4 hu4 hf4 hE4U4 hK4 (by omega) hdens4
  have hu3 : Uniform E3 := fun e he => hu4 e (hE34 he)
  have hf3 : IsTenEightFree E3 := fun S hS => hf4 S (Subset.trans hS hE34)
  obtain ⟨U2, E2, _, hE23, hE2U2, hK2, h18_2, hdens2⟩ :=
    elim_step (t := 3) (by decide) (by decide) hc U3 E3 hu3 hf3 hE3U3 hK3 (by omega) hdens3
  have hu2 : Uniform E2 := fun e he => hu3 e (hE23 he)
  have hf2 : IsTenEightFree E2 := fun S hS => hf3 S (Subset.trans hS hE23)
  have hG8 : IsG8Free E2 := ⟨fun S hS h2 h7 => hK2 S.card h2 h7 S hS rfl, hf2⟩
  have hU2_pos : 1 ≤ U2.card := by omega
  obtain ⟨F, hFu, hFg8, hFcard⟩ := reindex_graph hu2 hG8 hE2U2
  have hbound := hfin U2.card F hFu hFg8 hU2_pos
  have hbound_r : (16 : ℝ) * (E2.card : ℝ) < 3 * (U2.card : ℝ) ^ 2 := by
    rw [← hFcard]; exact_mod_cast hbound
  have hU2_r_pos : (0 : ℝ) < (U2.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < (U2.card : ℝ) := by exact_mod_cast (by omega : 0 < U2.card)
    positivity
  nlinarith

open scoped Classical in
theorem f3_10_8_upper_bound_of_finite
    (hfin : ∀ (m : ℕ) (F : Graph (Fin m)), Uniform F → IsG8Free F → 1 ≤ m → 16 * F.card < 3 * m ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, (f3_10_8 n : ℝ) / (n : ℝ) ^ 2 ≤ 3 / 16 + ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := asymptotic_upper_bound_of_finite hfin ε hε
  refine ⟨N₀, fun n hn => ?_⟩
  let S := @Finset.filter (Graph (Fin n)) (fun E => Uniform E ∧ IsTenEightFree E)
    (fun _ => Classical.propDecidable _) univ
  have hSne : S.Nonempty := ⟨∅, @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _ |>.mpr
    ⟨mem_univ _, by simp [Uniform], by simp [IsTenEightFree]⟩⟩
  obtain ⟨E, hES, hEeq⟩ := exists_mem_eq_sup S hSne Finset.card
  obtain ⟨_, hu, hf⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hES
  change ((S.sup Finset.card : ℕ) : ℝ) / (n : ℝ) ^ 2 ≤ 3 / 16 + ε
  rw [hEeq]
  exact hN₀ n hn E hu hf

theorem f3_10_8_limsup_le_of_finite
    (hfin : ∀ (m : ℕ) (F : Graph (Fin m)), Uniform F → IsG8Free F → 1 ≤ m → 16 * F.card < 3 * m ^ 2) :
    Filter.limsup (fun n : ℕ => (f3_10_8 n : ℝ) / (n : ℝ) ^ 2) Filter.atTop ≤ 3 / 16 := by
  have hub := f3_10_8_upper_bound_of_finite hfin
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ => (f3_10_8 n : ℝ) / (n : ℝ) ^ 2) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n => by positivity)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hub ε hε
  exact Filter.limsup_le_of_le hcob (Filter.eventually_atTop.mpr ⟨N₀, hN₀⟩)

theorem f3_10_8_tendsto_of_lower_bound
    (hfin : ∀ (m : ℕ) (F : Graph (Fin m)), Uniform F → IsG8Free F → 1 ≤ m → 16 * F.card < 3 * m ^ 2)
    (hlb : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 / 16 - ε ≤ (f3_10_8 n : ℝ) / (n : ℝ) ^ 2) :
    Filter.Tendsto (fun n : ℕ => (f3_10_8 n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds (3 / 16)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := f3_10_8_upper_bound_of_finite hfin (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hlb (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end BESPi8

