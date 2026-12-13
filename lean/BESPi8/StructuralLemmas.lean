module

public import BESPi8.HypergraphCore

@[expose] public section

namespace BESPi8
open Finset
variable {V : Type} [DecidableEq V] {G A B : Graph V} {Q P : Parts V}

theorem small_in_parent (hu : Uniform G) (ha : A ⊆ G) (hb : B ⊆ G)
    (hn : ∀ q : Finset V, q.card = 2 → Claim A q 1 → Claim B q 1 → False)
    (p : Finset V) : ∀ j, j ≤ 2 → Claim (A ∪ B) p j → Claim A p j ∨ Claim B p j := by
  rintro j hj ⟨S,hS,hs,hv⟩
  by_cases h₁ : S ⊆ A
  · exact Or.inl ⟨S,h₁,hs,hv⟩
  by_cases h₂ : S ⊆ B
  · exact Or.inr ⟨S,h₂,hs,hv⟩
  obtain ⟨b,hbS,hbA⟩ := not_subset.mp h₁
  obtain ⟨a,haS,haB⟩ := not_subset.mp h₂
  have haa := (mem_union.mp (hS haS)).resolve_right haB
  have hbb := (mem_union.mp (hS hbS)).resolve_left hbA
  have hab : a ∪ b ⊆ p ∪ verts S := Subset.trans
    (union_subset (show a ⊆ verts S from subset_biUnion_of_mem id haS)
      (show b ⊆ verts S from subset_biUnion_of_mem id hbS)) subset_union_right
  have hc := card_le_card hab
  have hi := card_union_add_card_inter a b
  have hca := hu a (ha haa)
  have hcb := hu b (hb hbb)
  obtain ⟨q,hq,hcq⟩ := exists_subset_card_eq (s := a ∩ b) (n := 2) (by omega)
  apply False.elim
  apply hn q hcq
  · exact ⟨{a}, singleton_subset_iff.mpr haa, card_singleton _, by
      rw [verts_single, union_eq_right.mpr (Subset.trans hq inter_subset_left), hca]⟩
  · exact ⟨{b}, singleton_subset_iff.mpr hbb, card_singleton _, by
      rw [verts_single, union_eq_right.mpr (Subset.trans hq inter_subset_right), hcb]⟩

theorem low_in_parent (hu : Uniform G) (ha : A ⊆ G) (hb : B ⊆ G)
    (hn : ¬ R8 A B) (p : Finset V) (hl : low (mask (A ∪ B) p) = true) :
    low (mask A p) = true ∨ low (mask B p) = true := by
  rw [low_iff, low_iff]
  have step := small_in_parent hu ha hb (fun q hq h k =>
    hn ⟨q,hq,(low_iff _ _).mpr (Or.inl h),(low_iff _ _).mpr (Or.inl k)⟩) p
  rcases (low_iff _ _).mp hl with h | h
  · exact (step 1 (by decide) h).imp Or.inl Or.inl
  · exact (step 2 (by decide) h).imp Or.inr Or.inr

theorem preserved_aux (hu : Uniform G) (hq : PhaseOne G Q) (hp : PhaseTwo G Q P) :
    ClosedFor R8 P := by
  have liftClaim : ∀ X ∈ P, ∀ p, low (mask X p) = true →
      ∃ F ∈ Q, F ⊆ X ∧ low (mask F p) = true := by
    intro X hx p hl
    rcases hp.2.1 X hx with h | ⟨A,ha,B,hb,hne,_,rfl⟩
    · exact ⟨X,h,Subset.rfl,hl⟩
    · rcases low_in_parent hu (part_sub hq.1 ha) (part_sub hq.1 hb)
        (hq.2.2 A ha B hb hne) p hl with h | h
      · exact ⟨A,ha,subset_union_left,h⟩
      · exact ⟨B,hb,subset_union_right,h⟩
  rintro X hx Y hy hxy ⟨p,hp',hxl,hyl⟩
  obtain ⟨F,hf,hfx,hfl⟩ := liftClaim X hx p hxl
  obtain ⟨H,hh,hhy,hhl⟩ := liftClaim Y hy p hyl
  have hne : F ≠ H := by
    intro heq
    subst H
    obtain ⟨e,he⟩ := hq.1.2.1 F hf
    exact disjoint_left.mp (hp.1.2.2 X hx Y hy hxy) (hfx he) (hhy he)
  exact hq.2.2 F hf H hh hne ⟨p,hp',hfl,hhl⟩

def sizeOK (m : ℕ) := m = 6 ∨ m = 7 ∨ m = 9

theorem size_floor (hf : IsG8Free G) (hs : sizeOK G.card) :
    G.card + 2 ≤ (verts G).card := by
  rcases hs with h | h | h
  · exact hf.1 G Subset.rfl (by omega) (by omega)
  · exact hf.1 G Subset.rfl (by omega) (by omega)
  · obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (s := G) (n := 8) (by omega)
    rw [h]
    exact (hf.2 S hS hc).trans (card_le_card (verts_mono hS))

theorem free_sub (hf : IsG8Free G) (ha : A ⊆ G) : IsG8Free A :=
  ⟨fun S h => hf.1 S (Subset.trans h ha), fun S h => hf.2 S (Subset.trans h ha)⟩

theorem intersection_aux (hf : IsG8Free G) (ha : A ⊆ G) (hb : B ⊆ G)
    (hd : Disjoint A B) (hta : (verts A).card = A.card + 2)
    (htb : (verts B).card = B.card + 2) (hm : sizeOK (A.card + B.card))
    (p : Finset V) (hp : p.card = 2) (hpa : p ⊆ verts A) (hpb : p ⊆ verts B) :
    verts A ∩ verts B = p := by
  have hcard := card_union_of_disjoint hd
  have hl := size_floor (free_sub hf (union_subset ha hb)) (by rw [hcard]; exact hm)
  rw [verts_union] at hl
  have ht := card_union_add_card_inter (verts A) (verts B)
  exact (eq_of_subset_of_card_le (subset_inter hpa hpb) (by omega)).symm

-- An entry is a seven-bit mask, plus 128 for the matched type.
def pay {R : Type} (w₁ w₂ : ℕ → R) (s : ℕ) := if s < 128 then w₁ s else w₂ (s % 128)

def compatible (s t : ℕ) : Bool :=
  !(low (s % 128) && low (t % 128)) &&
    !(decide (s < 128) && decide (t < 128) && exactRule s t)

def PairBound {R : Type} [AddCommMonoid R] [LE R] (w₁ w₂ : ℕ → R) (D : R) :=
  ∀ (ι : Type) (I : Finset ι) (s : ι → ℕ),
    (∀ i ∈ I, s i < 256) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → compatible (s i) (s j) = true) →
    (∀ a : ι → ℕ, (∀ i ∈ I, picks (s i % 128) (a i) = true) → (∑ i ∈ I, a i) ≠ 8) →
    (∑ i ∈ I, pay w₁ w₂ (s i)) ≤ D

def tag (b : Bool) (s : ℕ) := if b then s else s + 128

theorem tag_mod {s : ℕ} (hs : s < 128) (b : Bool) : tag b s % 128 = s := by
  cases b <;> simp [tag, Nat.mod_eq_of_lt hs]

theorem tag_compat {s t : ℕ} {b c : Bool} (hs : s < 128) (ht : t < 128)
    (h₁ : low s = true → low t = true → False)
    (h₂ : b = true → c = true → exactRule s t = true → False) :
    compatible (tag b s) (tag c t) = true := by
  unfold compatible
  rw [tag_mod hs, tag_mod ht]
  have hl : (low s && low t) = false := by
    cases h : low s with
    | false => rfl
    | true =>
      cases k : low t with
      | false => rfl
      | true => exact (h₁ h k).elim
  rw [hl]
  have tagSmall (a : Bool) (x : ℕ) (hx : x < 128) : decide (tag a x < 128) = a := by
    cases a <;> simp [tag,hx]
  rw [tagSmall b s hs,tagSmall c t ht]
  cases b <;> cases c
  · rfl
  · rfl
  · rfl
  · have he : exactRule s t = false := by
      cases h : exactRule s t with
      | false => rfl
      | true => exact (h₂ rfl rfl h).elim
    exact congrArg (fun q : Bool => (!false) && !(true && true && q)) he

def LocalBound {R : Type} [Semiring R] [LE R] (w : ℕ → R) (K : R) (F : Graph V) : Prop :=
  K * (F.card : R) ≤ ∑ p ∈ (verts F).powersetCard 2, w (mask F p)

def Conclusions (n m : ℕ) := 8 * m ≤ 3 * n.choose 2 ∧ (1 ≤ n → 16 * m < 3 * n ^ 2)

theorem final_count {n m K D : ℕ} (hd : 0 < D) (hr : 3 * K = 8 * D)
    (h : K * m ≤ D * n.choose 2) : Conclusions n m := by
  have h₀ : 8 * m ≤ 3 * n.choose 2 := by
    apply le_of_mul_le_mul_left _ hd
    calc
      D * (8 * m) = (8 * D) * m := by ring
      _ = 3 * (K * m) := by rw [← hr]; ring
      _ ≤ 3 * (D * n.choose 2) := Nat.mul_le_mul_left 3 h
      _ = D * (3 * n.choose 2) := by ring
  refine ⟨h₀, fun hn => ?_⟩
  rw [Nat.choose_two_right] at h₀
  have he : n * (n - 1) + n = n ^ 2 := by
    have h₁ : (n-1).succ = n := Nat.sub_add_cancel hn
    rw [pow_two, ← Nat.mul_succ, h₁]
  omega

theorem weighting_aux {n : ℕ} {K D : ℝ} {E : Graph (Fin n)} {S T : Parts (Fin n)}
    (w₁ w₂ : ℕ → ℝ) (hd : 0 < D) (hr : 3 * K = 8 * D)
    (hw : ∀ s < 128, 0 ≤ w₂ s ∧ w₂ s ≤ w₁ s ∧ w₁ s ≤ D)
    (ht : PhaseTwo E S T) (hlow : ClosedFor R8 T)
    (havoid : ∀ p : Finset (Fin n), p.card = 2 → ∀ a : Graph (Fin n) → ℕ,
      (∀ X ∈ T, a X ∈ claims X p) → (∑ X ∈ T, a X) ≠ 8)
    (h₁ : ∀ X ∈ S, LocalBound w₁ K X)
    (h₂ : ∀ X, Matched S X → LocalBound w₂ K X)
    (hpair : PairBound w₁ w₂ D) : Conclusions n E.card := by
  let U := (univ : Finset (Fin n)).powersetCard 2
  let entry := fun (p : Finset (Fin n)) (X : Graph (Fin n)) => tag (decide (X ∈ S)) (mask X p)
  have hcol : ∀ p ∈ U, (∑ X ∈ T, pay w₁ w₂ (entry p X)) ≤ D := by
    intro p hpu
    have hp := (mem_powersetCard.mp hpu).2
    apply hpair _ T (entry p)
    · intro X _
      have hx : mask X p < 128 := encode_lt _
      simp only [entry, tag]
      split <;> omega
    · intro X hx Y hy hne
      apply tag_compat (encode_lt _) (encode_lt _)
      · exact fun h k => hlow X hx Y hy hne ⟨p,hp,h,k⟩
      · exact fun h k r => ht.2.2 X (mem_inter.mpr ⟨hx,of_decide_eq_true h⟩)
          Y (mem_inter.mpr ⟨hy,of_decide_eq_true k⟩) hne ⟨p,hp,r⟩
    · intro a ha
      apply havoid p hp a
      intro X hx
      have h := ha X hx
      unfold entry at h
      rw [tag_mod (show mask X p < 128 from encode_lt _), pick_mask] at h
      exact h
  have hrow : ∀ X ∈ T, K * X.card ≤ ∑ p ∈ U, pay w₁ w₂ (entry p X) := by
    intro X hx
    have hsub : (verts X).powersetCard 2 ⊆ U := by
      intro p hp
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hp).2⟩
    have hnonneg : ∀ p ∈ U, p ∉ (verts X).powersetCard 2 → 0 ≤ pay w₁ w₂ (entry p X) := by
      intro p _ _
      unfold pay
      split
      next h => exact (hw _ h).1.trans (hw _ h).2.1
      · exact (hw _ (Nat.mod_lt _ (by decide : 0 < 128))).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub hnonneg)
    by_cases h : X ∈ S
    · refine le_trans (h₁ X h) (sum_le_sum fun p _ => ?_)
      have hm : mask X p < 128 := encode_lt _
      simp [entry, h, tag, pay, hm]
    · refine le_trans (h₂ X ((ht.2.1 X hx).resolve_left h)) (sum_le_sum fun p _ => ?_)
      have hm : mask X p < 128 := encode_lt _
      have hn : ¬ mask X p + 128 < 128 := by omega
      simp only [entry, tag, decide_eq_true_eq, ite_eq_right h, pay, ite_eq_right hn,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm, le_refl]
  have hcard : E.card = ∑ X ∈ T, X.card := by
    rw [← ht.1.1]
    exact card_biUnion (fun _ hx _ hy hne => ht.1.2.2 _ hx _ hy hne)
  have hsum : K * E.card ≤ D * (n.choose 2 : ℝ) := by
    rw [hcard, Nat.cast_sum, mul_sum]
    refine le_trans (sum_le_sum hrow) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum hcol) ?_
    rw [sum_const, nsmul_eq_mul]
    have hU : U.card = n.choose 2 := by
      unfold U
      rw [card_powersetCard,card_univ,Fintype.card_fin]
    rw [hU,mul_comm]
  have hclaim : (8:ℝ) * E.card ≤ 3 * (n.choose 2 : ℝ) := by
    apply le_of_mul_le_mul_left _ hd
    calc
      D * (8 * E.card) = (8 * D) * E.card := by ring
      _ = 3 * (K * E.card) := by rw [← hr]; ring
      _ ≤ 3 * (D * (n.choose 2 : ℝ)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = D * (3 * (n.choose 2 : ℝ)) := by ring
  exact final_count (K := 8) (D := 3) (by decide) (by decide) (by exact_mod_cast hclaim)

end BESPi8
