module

public import BESPi8.IntVerify
public import BESPi8.OrbVerify
public import BESPi8.ExtVerify

@[expose] public section

namespace BESPi8
open Finset

theorem claim_support_subset {V : Type} [DecidableEq V] {F S : Graph V} {p : Finset V} {j : ℕ}
    (hu : Uniform F) (hf : IsG8Free F) (hS : S ⊆ F) (hj1 : 1 ≤ j) (hj7 : j ≤ 7)
    (hcard : S.card = j) (hv : (p ∪ verts S).card ≤ j + 2) :
    p ⊆ verts S := by
  have hvs : j + 2 ≤ (verts S).card := by
    by_cases h1 : S.card = 1
    · obtain ⟨e, rfl⟩ := card_eq_one.mp h1
      rw [verts_single, hu e (hS (mem_singleton_self _))]
      omega
    · rw [← hcard]
      exact hf.1 S hS (by omega) (by omega)
  have heq := eq_of_subset_of_card_le (subset_union_right (s₁ := p) (s₂ := verts S))
    (hv.trans hvs)
  rw [heq]
  exact subset_union_left

theorem seed_code_mem_C1 : 0x208023 ∈ C1 := by
  have h1 : 0x208023 ∈ shard01 := by decide +kernel
  exact List.mem_append_left _ h1

theorem graphOf_seed : graphOf 0x208023 = {{0, 1, 2}} := by decide +kernel

theorem seed_occurs {V : Type} [DecidableEq V] {e : Finset V} (he : e.card = 3) :
    Occurs C1 ({e} : Graph V) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp he
  let g : V → ℕ := fun x => if x = a then 0 else if x = b then 1 else 2
  refine ⟨0x208023, seed_code_mem_C1, g, ?_, ?_⟩
  · rw [verts_single]
    intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    simp only [g] at hxy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp_all [Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  · rw [graphOf_seed, relabel, image_singleton]
    congr 1
    ext k
    simp only [mem_image, mem_insert, mem_singleton, g]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp [Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, Or.inl rfl, by simp⟩
      · exact ⟨b, Or.inr (Or.inl rfl), by simp [Ne.symm hab]⟩
      · exact ⟨c, Or.inr (Or.inr rfl), by simp [Ne.symm hac, Ne.symm hbc]⟩

theorem verts_image_image {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (E : Graph α) :
    verts (E.image (Finset.image f)) = (verts E).image f := by
  simp only [verts, image_biUnion, biUnion_image, id_eq]

theorem occurs_of_edge_bijection {V : Type} [DecidableEq V] {H : Graph V}
    (hu : Uniform H) (hf : IsG8Free H)
    (c : ℕ) (hc : c ∈ C1) (φ : ℕ → V)
    (himg : (graphOf c).image (Finset.image φ) = H)
    (hcard : (graphOf c).card = H.card) :
    Occurs C1 H := by
  classical
  induction hn : orderOfRow c using Nat.strong_induction_on generalizing c φ with
  | _ n ih =>
    have hraw := c1_all_rawOK c hc
    obtain ⟨_, hvc, huc, hmc⟩ := rawOK_sound hraw
    have hfc : IsG8Free (graphOf c) := (catalogue_sound c hc).1.2.1
    have hφ_edge_inj : Set.InjOn (Finset.image φ) (graphOf c : Set (Finset ℕ)) :=
      card_image_iff.mp (himg ▸ hcard.symm)
    by_cases hinj : Set.InjOn φ (verts (graphOf c))
    · let ψ : V → ℕ := fun v =>
        if h : ∃ x ∈ verts (graphOf c), φ x = v then Classical.choose h else 0
      have hψφ : ∀ x ∈ verts (graphOf c), ψ (φ x) = x := by
        intro x hx
        have hex : ∃ z ∈ verts (graphOf c), φ z = φ x := ⟨x, hx, rfl⟩
        simp only [ψ, hex, ↓reduceDIte]
        have hs := Classical.choose_spec hex
        exact hinj hs.1 hx hs.2
      have hvH : verts H = (verts (graphOf c)).image φ := by
        rw [← himg, verts_image_image]
      refine ⟨c, hc, ψ, ?_, ?_⟩
      · intro u hu' v hv' huv
        rw [hvH, mem_coe, mem_image] at hu' hv'
        obtain ⟨x, hx, rfl⟩ := hu'
        obtain ⟨y, hy, rfl⟩ := hv'
        rw [hψφ x hx, hψφ y hy] at huv
        rw [huv]
      · rw [relabel, ← himg, image_image]
        have hcomp : ∀ e ∈ graphOf c, (e.image φ).image ψ = e := by
          intro e he
          rw [image_image]
          ext z
          simp only [mem_image, Function.comp_apply]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rw [hψφ w (mem_biUnion.mpr ⟨e, he, hw⟩)]
            exact hw
          · intro hz
            exact ⟨z, hz, hψφ z (mem_biUnion.mpr ⟨e, he, hz⟩)⟩
        conv_rhs => rw [← Finset.image_id (s := graphOf c)]
        exact image_congr (fun e he => hcomp e he)
    · -- φ is not injective on verts (graphOf c) = range (orderOfRow c).
      unfold Set.InjOn at hinj
      push Not at hinj
      obtain ⟨a, ha, b, hb, hφab, hne⟩ := hinj
      rw [mem_coe, hvc, mem_range] at ha hb
      let x := min a b
      let y := max a b
      have hxy : x < y := by
        rcases lt_or_gt_of_ne hne with h | h
        · simp [x, y, h.le, h]
        · simp [x, y, h.le, h]
      have hy : y < orderOfRow c := max_lt ha hb
      have hφxy : φ x = φ y := by
        rcases le_total a b with h | h
        · simp [x, y, h, hφab]
        · simp [x, y, h, hφab.symm]
      have hint := c1_internal_closed c hc x y hxy hy
      rcases hint with ⟨j, hj1, hj7, ⟨S, hS, hScard, hSv⟩⟩ |
                       ⟨S, hS, hScard, hxS, hyS, hSv⟩ |
                       ⟨d, hd, p, hord, hcnt, hpxy, hrel⟩
      · -- Contradiction: a 1..7-claim collapses to a forbidden (≤ j+1)-vertex j-edge config in H.
        have hpS : {x, y} ⊆ verts S := claim_support_subset huc hfc hS hj1 hj7 hScard hSv
        have hxS : x ∈ verts S := hpS (by simp)
        have hyS : y ∈ verts S := hpS (by simp)
        have hSv_eq : {x, y} ∪ verts S = verts S := union_eq_right.mpr hpS
        rw [hSv_eq] at hSv
        let T := S.image (Finset.image φ)
        have hTH : T ⊆ H := by rw [← himg]; exact image_subset_image hS
        have hTcard : T.card = j := by
          rw [card_image_of_injOn (hφ_edge_inj.mono (by exact_mod_cast hS)), hScard]
        have hnotinj : ¬ Set.InjOn φ (verts S) := fun hi => hxy.ne (hi hxS hyS hφxy)
        have hTverts_lt : (verts T).card < (verts S).card := by
          rw [verts_image_image]
          exact lt_of_le_of_ne card_image_le (fun heq => hnotinj (card_image_iff.mp heq))
        by_cases hj_one : j = 1
        · subst hj_one
          obtain ⟨e, heT⟩ := card_eq_one.mp hTcard
          rw [heT] at hTH hTverts_lt
          have heH : e ∈ H := hTH (mem_singleton_self _)
          have hce := hu e heH
          rw [verts_single] at hTverts_lt
          omega
        · have hge := hf.1 T hTH (by omega) (by omega)
          omega
      · -- Contradiction: an 8-edge 11-vertex witness collapses to ≤ 10 vertices in H.
        let T := S.image (Finset.image φ)
        have hTH : T ⊆ H := by rw [← himg]; exact image_subset_image hS
        have hTcard : T.card = 8 := by
          rw [card_image_of_injOn (hφ_edge_inj.mono (by exact_mod_cast hS)), hScard]
        have hnotinj : ¬ Set.InjOn φ (verts S) := fun hi => hxy.ne (hi hxS hyS hφxy)
        have hTverts_lt : (verts T).card < (verts S).card := by
          rw [verts_image_image]
          exact lt_of_le_of_ne card_image_le (fun heq => hnotinj (card_image_iff.mp heq))
        have hge := hf.2 T hTH hTcard
        omega
      · -- Valid internal gluing: contract to d ∈ C1 with orderOfRow d = orderOfRow c - 1.
        have hrawD := c1_all_rawOK d hd
        obtain ⟨_, hvd, _, hmd⟩ := rawOK_sound hrawD
        obtain ⟨φ', hφ'⟩ := internal_factor_exists hvc hvd hord hxy hy hpxy hrel hφxy
        have hlt : orderOfRow d < n := by omega
        apply ih (orderOfRow d) hlt d hd φ' ?_ ?_ rfl
        · rw [← hrel, relabel, image_image]
          rw [← himg]
          apply image_congr
          intro e he
          dsimp only [Function.comp_apply]
          rw [image_image]
          apply image_congr
          intro z hz
          have hz_lt : z < orderOfRow c := by
            have : z ∈ verts (graphOf c) := mem_biUnion.mpr ⟨e, he, hz⟩
            rw [hvc, mem_range] at this
            exact this
          exact hφ' z hz_lt
        · rw [hmd, hcnt, ← hmc, hcard]

theorem orient_two {V : Type} [DecidableEq V] {p : Finset V} {gA gB : V → ℕ}
    {uA vA uB vB : ℕ} (hp : p.card = 2) (hA : p.image gA = {uA, vA})
    (hB : p.image gB = {uB, vB}) (huvA : uA < vA) (huvB : uB < vB) :
    ∃ flip : Bool, ∀ (fA fB : ℕ → ℕ),
      fA uA = fB (if flip then vB else uB) →
      fA vA = fB (if flip then uB else vB) →
      ∀ z ∈ p, fA (gA z) = fB (gB z) := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hp
  have hgA : (gA x = uA ∧ gA y = vA) ∨ (gA x = vA ∧ gA y = uA) := by
    have h1 : gA x ∈ ({uA, vA} : Finset ℕ) := hA ▸ mem_image_of_mem gA (by simp)
    have h2 : gA y ∈ ({uA, vA} : Finset ℕ) := hA ▸ mem_image_of_mem gA (by simp)
    have h3 : uA ∈ ({x, y} : Finset V).image gA := hA.symm ▸ (by simp)
    have h4 : vA ∈ ({x, y} : Finset V).image gA := hA.symm ▸ (by simp)
    simp only [mem_insert, mem_singleton, mem_image] at h1 h2 h3 h4
    have hne : uA ≠ vA := huvA.ne
    grind
  have hgB : (gB x = uB ∧ gB y = vB) ∨ (gB x = vB ∧ gB y = uB) := by
    have h1 : gB x ∈ ({uB, vB} : Finset ℕ) := hB ▸ mem_image_of_mem gB (by simp)
    have h2 : gB y ∈ ({uB, vB} : Finset ℕ) := hB ▸ mem_image_of_mem gB (by simp)
    have h3 : uB ∈ ({x, y} : Finset V).image gB := hB.symm ▸ (by simp)
    have h4 : vB ∈ ({x, y} : Finset V).image gB := hB.symm ▸ (by simp)
    simp only [mem_insert, mem_singleton, mem_image] at h1 h2 h3 h4
    have hne : uB ≠ vB := huvB.ne
    grind
  rcases hgA with ⟨hAx, hAy⟩ | ⟨hAx, hAy⟩ <;> rcases hgB with ⟨hBx, hBy⟩ | ⟨hBx, hBy⟩
  · refine ⟨false, fun fA fB h1 h2 z hz => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    rcases mem_insert.mp hz with rfl | hz'
    · rw [hAx, hBx, h1]
    · rw [mem_singleton.mp hz', hAy, hBy, h2]
  · refine ⟨true, fun fA fB h1 h2 z hz => ?_⟩
    simp only [↓reduceIte] at h1 h2
    rcases mem_insert.mp hz with rfl | hz'
    · rw [hAx, hBx, h1]
    · rw [mem_singleton.mp hz', hAy, hBy, h2]
  · refine ⟨true, fun fA fB h1 h2 z hz => ?_⟩
    simp only [↓reduceIte] at h1 h2
    rcases mem_insert.mp hz with rfl | hz'
    · rw [hAx, hBx, h2]
    · rw [mem_singleton.mp hz', hAy, hBy, h1]
  · refine ⟨false, fun fA fB h1 h2 z hz => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    rcases mem_insert.mp hz with rfl | hz'
    · rw [hAx, hBx, h2]
    · rw [mem_singleton.mp hz', hAy, hBy, h1]

theorem merge_occurs {V : Type} [DecidableEq V] {A B : Graph V}
    (hu : Uniform (A ∪ B)) (hf : IsG8Free (A ∪ B))
    (hdis : Disjoint A B) (hr : R8 A B) (hA : Occurs C1 A) (hB : Occurs C1 B) :
    Occurs C1 (A ∪ B) := by
  classical
  obtain ⟨p, hp, hlowA, hlowB⟩ := hr
  obtain ⟨cA, hcA, gA, hgA, heA⟩ := hA
  obtain ⟨cB, hcB, gB, hgB, heB⟩ := hB
  have huA : Uniform A := fun e he => hu e (mem_union_left _ he)
  have huB : Uniform B := fun e he => hu e (mem_union_right _ he)
  have hfA : IsG8Free A := free_sub hf subset_union_left
  have hfB : IsG8Free B := free_sub hf subset_union_right
  have hmA_ne : mask A p ≠ 0 := by
    intro h0; rw [h0] at hlowA; simp [low] at hlowA
  have hmB_ne : mask B p ≠ 0 := by
    intro h0; rw [h0] at hlowB; simp [low] at hlowB
  have hpA : p ⊆ verts A := supports_active huA hfA hmA_ne
  have hpB : p ⊆ verts B := supports_active huB hfB hmB_ne
  -- No sum of claims from A and B can equal 8.
  have havoid : ∀ a ∈ claims A p, ∀ b ∈ claims B p, a + b ≠ 8 := by
    intro a ha b hb hab
    have hcomb := combine_claims hp hdis (claim_witness hp ha) (claim_witness hp hb)
    rw [hab] at hcomb
    obtain ⟨S, hS, hScard, hSv⟩ := hcomb
    have hge := hf.2 S hS hScard
    have hle := card_le_card (subset_union_right (s₁ := p) (s₂ := verts S))
    omega
  -- Reduce (cA, p.image gA) to a verified orbit rep.
  have orbit_reduce : ∀ {X : Graph V} {c : ℕ} {g : V → ℕ},
      c ∈ C1 → Set.InjOn g (verts X) → relabel g X = graphOf c →
      p ⊆ verts X → low (mask X p) = true →
      (∀ a ∈ claims X p, a ≠ 6 ∨ a ≠ 7 → True) →
      (¬ (Claim X p 6 ∧ Claim X p 7)) →
      ∃ s t oidx g', orbTreeOf s = some t ∧ orbCode (t.get oidx) = c ∧
        Set.InjOn g' (verts X) ∧ relabel g' X = graphOf c ∧
        p.image g' = {orbU (t.get oidx), orbV (t.get oidx)} := by
    intro X c g hc hg he hpX hlowX _ hnot67
    have hraw := c1_all_rawOK c hc
    obtain ⟨_, hvc, _, _⟩ := rawOK_sound hraw
    have hpimg_card : (p.image g).card = 2 := (card_image_of_injOn (restrict_label hg hpX)).trans hp
    have hpimg_sub : p.image g ⊆ range (orderOfRow c) := by
      rw [← hvc, ← he, verts_label]; exact image_subset_image hpX
    have hpimg_mem : p.image g ∈ (range (orderOfRow c)).powersetCard 2 :=
      mem_powersetCard.mpr ⟨hpimg_sub, hpimg_card⟩
    obtain ⟨hxy, hy⟩ := pair_coords hpimg_mem
    let x := leftEnd (p.image g)
    let y := rightEnd (p.image g)
    have hpeq : p.image g = {x, y} := endpoints hpimg_card
    have hlow' : low (mask (graphOf c) {x, y}) = true := by
      rw [← hpeq, ← he, label_mask hg hpX]; exact hlowX
    rcases c1_orb_closed c hc x y hxy hy hlow' with ⟨h6, h7⟩ | ⟨s, t, oidx, htree, hcode, aut, haut_inj, haut_rel, haut_img⟩
    · exfalso
      apply hnot67
      rw [← he, ← hpeq] at h6 h7
      exact ⟨(label_claim hg hpX 6).mp h6, (label_claim hg hpX 7).mp h7⟩
    · refine ⟨s, t, oidx, aut ∘ g, htree, hcode, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        have hga : g a ∈ verts (graphOf c) := by
          rw [← he, verts_label]; exact mem_image_of_mem g ha
        have hgb : g b ∈ verts (graphOf c) := by
          rw [← he, verts_label]; exact mem_image_of_mem g hb
        exact hg ha hb (haut_inj hga hgb hab)
      · rw [← relabel_comp, he, haut_rel]
      · rw [← image_image, hpeq, haut_img]
  have hnot67A : ¬ (Claim A p 6 ∧ Claim A p 7) := by
    rintro ⟨h6, h7⟩
    have h6m : 6 ∈ claims A p := mem_claims.mpr (Or.inr ⟨⟨by decide, by decide⟩, h6⟩)
    have h7m : 7 ∈ claims A p := mem_claims.mpr (Or.inr ⟨⟨by decide, by decide⟩, h7⟩)
    rcases (low_iff B p).mp hlowB with h1 | h2
    · exact havoid 7 h7m 1 (mem_claims.mpr (Or.inr ⟨⟨by decide, by decide⟩, h1⟩)) rfl
    · exact havoid 6 h6m 2 (mem_claims.mpr (Or.inr ⟨⟨by decide, by decide⟩, h2⟩)) rfl
  have hnot67B : ¬ (Claim B p 6 ∧ Claim B p 7) := by
    rintro ⟨h6, h7⟩
    have h6m : 6 ∈ claims B p := mem_claims.mpr (Or.inr ⟨⟨by decide, by decide⟩, h6⟩)
    have h7m : 7 ∈ claims B p := mem_claims.mpr (Or.inr ⟨⟨by decide, by decide⟩, h7⟩)
    rcases (low_iff A p).mp hlowA with h1 | h2
    · exact havoid 1 (mem_claims.mpr (Or.inr ⟨⟨by decide, by decide⟩, h1⟩)) 7 h7m rfl
    · exact havoid 2 (mem_claims.mpr (Or.inr ⟨⟨by decide, by decide⟩, h2⟩)) 6 h6m rfl
  obtain ⟨sA, tA, iA, gA', htA, hcodeA, hgA', heA', hpA'⟩ :=
    orbit_reduce hcA hgA heA hpA hlowA (fun _ _ _ => trivial) hnot67A
  obtain ⟨sB, tB, iB, gB', htB, hcodeB, hgB', heB', hpB'⟩ :=
    orbit_reduce hcB hgB heB hpB hlowB (fun _ _ _ => trivial) hnot67B
  set rA := tA.get iA
  set rB := tB.get iB
  have hvalA : OrbRepValid sA rA := BTree.all_get (orbTreeOf_valid sA tA htA) iA
  have hvalB : OrbRepValid sB rB := BTree.all_get (orbTreeOf_valid sB tB htB) iB
  have hcompat : compatMasks sA sB = true := by
    apply compatMasks_of_avoids_eight (A := claims A p) (B := claims B p) _ _ havoid
    · intro j hj1 hj7 hbit
      have hcl := hvalA.2.2 j hj1 hj7 hbit
      rw [hcodeA, ← heA', ← hpA'] at hcl
      exact mem_claims.mpr (Or.inr ⟨⟨hj1, hj7⟩, (label_claim hgA' hpA j).mp hcl⟩)
    · intro j hj1 hj7 hbit
      have hcl := hvalB.2.2 j hj1 hj7 hbit
      rw [hcodeB, ← heB', ← hpB'] at hcl
      exact mem_claims.mpr (Or.inr ⟨⟨hj1, hj7⟩, (label_claim hgB' hpB j).mp hcl⟩)
  have hboth : ExtGluingBoth rA rB :=
    BTree.all2_get (c1_ext_all_compat sA sB tA tB htA htB hcompat) iA iB
  obtain ⟨flip, halign⟩ := orient_two hp hpA' hpB' hvalA.1 hvalB.1
  have hdir : ExtGluingDir rA rB flip := by cases flip; exact hboth.1; exact hboth.2
  obtain ⟨d, hd, fA, fB, hord, hcnt, h1, h2, hne, hrel⟩ := hdir
  have hrawA := c1_all_rawOK cA hcA
  have hrawB := c1_all_rawOK cB hcB
  have hrawD := c1_all_rawOK d hd
  obtain ⟨_, hvA, _, hmA⟩ := rawOK_sound hrawA
  obtain ⟨_, hvB, _, hmB⟩ := rawOK_sound hrawB
  obtain ⟨_, hvD, _, hmD⟩ := rawOK_sound hrawD
  rw [hcodeA] at hord hcnt hrel
  rw [hcodeB] at hord hcnt hrel
  have huA_lt : orbU rA < orderOfRow cA := hcodeA ▸ lt_trans hvalA.1 hvalA.2.1
  have hvA_lt : orbV rA < orderOfRow cA := hcodeA ▸ hvalA.2.1
  have huB_lt : orbU rB < orderOfRow cB := hcodeB ▸ lt_trans hvalB.1 hvalB.2.1
  have hvB_lt : orbV rB < orderOfRow cB := hcodeB ▸ hvalB.2.1
  have hqB0_lt : (if flip then orbV rB else orbU rB) < orderOfRow cB := by
    cases flip <;> simp [huB_lt, hvB_lt]
  have hqB1_lt : (if flip then orbU rB else orbV rB) < orderOfRow cB := by
    cases flip <;> simp [huB_lt, hvB_lt]
  obtain ⟨hfA_inj, hfB_inj, hinter, _⟩ :=
    ext_gluing_structure hvA hvB hvD hmA hmB hmD hord hcnt huA_lt hvA_lt hqB0_lt hqB1_lt
      h1 h2 hne hrel
  -- Build the surjective edge-bijection φ : verts (graphOf d) → verts (A ∪ B).
  have hfgA_inj : Set.InjOn (fA ∘ gA') (verts A) := by
    intro a ha b hb hab
    have hga : gA' a ∈ verts (graphOf cA) := by rw [← heA', verts_label]; exact mem_image_of_mem _ ha
    have hgb : gA' b ∈ verts (graphOf cA) := by rw [← heA', verts_label]; exact mem_image_of_mem _ hb
    exact hgA' ha hb (hfA_inj hga hgb hab)
  have hfgB_inj : Set.InjOn (fB ∘ gB') (verts B) := by
    intro a ha b hb hab
    have hga : gB' a ∈ verts (graphOf cB) := by rw [← heB', verts_label]; exact mem_image_of_mem _ ha
    have hgb : gB' b ∈ verts (graphOf cB) := by rw [← heB', verts_label]; exact mem_image_of_mem _ hb
    exact hgB' ha hb (hfB_inj hga hgb hab)
  have hagree : ∀ z ∈ p, fA (gA' z) = fB (gB' z) := halign fA fB h1 h2
  have hA_nonempty : A.Nonempty := by
    rcases (low_iff A p).mp hlowA with ⟨S, hS, hSc, _⟩ | ⟨S, hS, hSc, _⟩
    · exact (card_pos.mp (by omega)).mono hS
    · exact (card_pos.mp (by omega)).mono hS
  obtain ⟨e0, he0⟩ := hA_nonempty
  obtain ⟨v0, hv0⟩ := card_pos.mp (show 0 < e0.card by rw [huA e0 he0]; decide)
  let φ : ℕ → V := fun w =>
    if h : ∃ a ∈ verts A, fA (gA' a) = w then Classical.choose h
    else if h' : ∃ b ∈ verts B, fB (gB' b) = w then Classical.choose h'
    else v0
  have hφA : ∀ a ∈ verts A, φ (fA (gA' a)) = a := by
    intro a ha
    have hex : ∃ a' ∈ verts A, fA (gA' a') = fA (gA' a) := ⟨a, ha, rfl⟩
    simp only [φ, hex, ↓reduceDIte]
    have hs := Classical.choose_spec hex
    exact hfgA_inj hs.1 ha hs.2
  have hφB : ∀ b ∈ verts B, φ (fB (gB' b)) = b := by
    intro b hb
    by_cases hexA : ∃ a ∈ verts A, fA (gA' a) = fB (gB' b)
    · simp only [φ, hexA, ↓reduceDIte]
      have hs := Classical.choose_spec hexA
      set a := Classical.choose hexA
      have hw_inter : fB (gB' b) ∈ verts (relabel fA (graphOf cA)) ∩ verts (relabel fB (graphOf cB)) := by
        rw [mem_inter, verts_label, verts_label, ← heA', ← heB', verts_label, verts_label]
        refine ⟨?_, mem_image_of_mem fB (mem_image_of_mem gB' hb)⟩
        rw [← hs.2]
        exact mem_image_of_mem fA (mem_image_of_mem gA' hs.1)
      rw [hinter] at hw_inter
      have hw_p : fB (gB' b) ∈ p.image (fA ∘ gA') := by
        rw [← image_image, hpA', image_insert, image_singleton]
        exact hw_inter
      obtain ⟨z, hzp, hz_eq⟩ := mem_image.mp hw_p
      have hza : a = z := hfgA_inj hs.1 (hpA hzp) (hs.2.trans hz_eq.symm)
      have hzb : b = z := hfgB_inj hb (hpB hzp) (hz_eq.symm.trans (hagree z hzp))
      exact hza.trans hzb.symm
    · have hexB : ∃ b' ∈ verts B, fB (gB' b') = fB (gB' b) := ⟨b, hb, rfl⟩
      simp only [φ, hexA, hexB, ↓reduceDIte]
      have hs := Classical.choose_spec hexB
      exact hfgB_inj hs.1 hb hs.2
  have himgA : (relabel fA (graphOf cA)).image (Finset.image φ) = A := by
    rw [← heA', relabel_comp, relabel, image_image]
    conv_rhs => rw [← Finset.image_id (s := A)]
    apply image_congr
    intro e he
    dsimp only [Function.comp_apply, id_eq]
    rw [image_image]
    conv_rhs => rw [← Finset.image_id (s := e)]
    apply image_congr
    intro a ha
    exact hφA a (mem_biUnion.mpr ⟨e, he, ha⟩)
  have himgB : (relabel fB (graphOf cB)).image (Finset.image φ) = B := by
    rw [← heB', relabel_comp, relabel, image_image]
    conv_rhs => rw [← Finset.image_id (s := B)]
    apply image_congr
    intro e he
    dsimp only [Function.comp_apply, id_eq]
    rw [image_image]
    conv_rhs => rw [← Finset.image_id (s := e)]
    apply image_congr
    intro b hb
    exact hφB b (mem_biUnion.mpr ⟨e, he, hb⟩)
  have himgD : (graphOf d).image (Finset.image φ) = A ∪ B := by
    rw [← hrel, image_union, himgA, himgB]
  have hcardD : (graphOf d).card = (A ∪ B).card := by
    rw [card_union_of_disjoint hdis, hmD, hcnt, ← hmA, ← hmB, ← heA', ← heB',
      label_card hgA', label_card hgB']
  exact occurs_of_edge_bijection hu hf d hd φ himgD hcardD

theorem built_occurs {V : Type} [DecidableEq V] {G F : Graph V}
    (hu : Uniform G) (hf : IsG8Free G) (hsub : F ⊆ G) (hb : Built F) :
    Occurs C1 F := by
  refine hb (fun X => X ⊆ G → Occurs C1 X) ?_ ?_ hsub
  · intro e heG
    exact seed_occurs (hu e (heG (mem_singleton_self _)))
  · intro A B ihA ihB hdis hr hAB
    have hAG : A ⊆ G := Subset.trans subset_union_left hAB
    have hBG : B ⊆ G := Subset.trans subset_union_right hAB
    exact merge_occurs (fun e he => hu e (hAB he)) (free_sub hf hAB) hdis hr (ihA hAG) (ihB hBG)

theorem catalogue_coverage_aux {V : Type} [DecidableEq V] (G : Graph V)
    (hu : Uniform G) (hf : IsG8Free G) : CatalogueHyp C1 G := by
  obtain ⟨Q, hq⟩ := phase_one_exists G
  exact ⟨Q, hq, fun F hF => built_occurs hu hf (part_sub hq.1 hF) (hq.2.1 F hF)⟩

end BESPi8
