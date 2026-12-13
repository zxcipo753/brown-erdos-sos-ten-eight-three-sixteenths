module

public import Mathlib

@[expose] public section

namespace BESPi8
open Finset

abbrev Graph (V : Type) := Finset (Finset V)
abbrev Parts (V : Type) := Finset (Graph V)

variable {V : Type} [DecidableEq V]

def verts (F : Graph V) := F.biUnion id

def Uniform (G : Graph V) := ∀ e ∈ G, e.card = 3

def IsG8Free (G : Graph V) :=
  (∀ S ⊆ G, 2 ≤ S.card → S.card ≤ 7 → S.card + 2 ≤ (verts S).card) ∧
  (∀ S ⊆ G, S.card = 8 → 11 ≤ (verts S).card)

def Claim (F : Graph V) (p : Finset V) (j : ℕ) :=
  ∃ S ⊆ F, S.card = j ∧ (p ∪ verts S).card ≤ j + 2

open scoped Classical in
noncomputable def claims (F : Graph V) (p : Finset V) : Finset ℕ :=
  insert 0 (@Finset.filter ℕ (Claim F p) (fun _ => Classical.propDecidable _) (Icc 1 7))

noncomputable def claimSet (F : Graph V) (u v : V) := claims F {u,v}

def pack (l : List ℕ) (f : ℕ → Bool) : ℕ :=
  l.foldr (fun i x => (if f (i+1) then 2^i else 0) ||| x) 0

def encode (f : ℕ → Bool) := pack (List.range 7) f

noncomputable def mask (F : Graph V) (p : Finset V) :=
  encode fun j => decide (j ∈ claims F p)

def picks (s j : ℕ) : Bool := j == 0 || (decide (j ≤ 7) && s.testBit (j-1))

def low (s : ℕ) : Bool := s.testBit 0 || s.testBit 1

def rule (s t : ℕ) : Bool :=
  (s == 1 && t == 40) || (s == 5 && t == 40) || (s == 5 && t == 44) ||
  (s == 11 && t == 20) || (s == 1 && t == 20) || (s == 3 && t == 20)

def exactRule (s t : ℕ) : Bool := rule s t || rule t s

def R8 (F H : Graph V) :=
  ∃ p : Finset V, p.card = 2 ∧ low (mask F p) = true ∧ low (mask H p) = true

def R2 (F H : Graph V) :=
  ∃ p : Finset V, p.card = 2 ∧ exactRule (mask F p) (mask H p) = true

theorem bit_pack (l : List ℕ) (f : ℕ → Bool) (i : ℕ) :
    (pack l f).testBit i = true ↔ i ∈ l ∧ f (i+1) = true := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    change (((if f (a+1) then 2^a else 0) : ℕ) ||| pack l f).testBit i = true ↔ _
    by_cases h : f (a+1) = true
    · simp only [h, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq, ih, List.mem_cons]
      grind
    · simp only [ite_eq_right h, Nat.testBit_or, Nat.zero_testBit, Bool.false_or, ih, List.mem_cons]
      grind

theorem encode_lt (f : ℕ → Bool) : encode f < 128 := by
  by_contra! h
  obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n := 7) (x := encode f) h
  exact (Nat.not_lt_of_ge hi) (List.mem_range.mp ((bit_pack _ _ _).mp hb).1)

theorem mem_claims {F : Graph V} {p : Finset V} {j : ℕ} :
    j ∈ claims F p ↔ j = 0 ∨ (1 ≤ j ∧ j ≤ 7) ∧ Claim F p j := by
  simp only [claims, mem_insert, mem_filter, mem_Icc]

theorem pick_mask (F : Graph V) (p : Finset V) (j : ℕ) :
    picks (mask F p) j = true ↔ j ∈ claims F p := by
  cases j with
  | zero => simp [picks, mem_claims]
  | succ j =>
    simp only [picks, mask, encode, Nat.succ_sub_one, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, bit_pack, List.mem_range, mem_claims]
    grind

theorem low_iff (F : Graph V) (p : Finset V) :
    low (mask F p) = true ↔ Claim F p 1 ∨ Claim F p 2 := by
  simp only [low, mask, encode, Bool.or_eq_true, bit_pack, List.mem_range, decide_eq_true_eq,
    mem_claims]
  norm_num

theorem verts_mono {A B : Graph V} (h : A ⊆ B) : verts A ⊆ verts B :=
  biUnion_subset_biUnion_of_subset_left id h

theorem verts_union (A B : Graph V) : verts (A ∪ B) = verts A ∪ verts B :=
  union_biUnion

theorem verts_single (e : Finset V) : verts ({e} : Graph V) = e := by
  simp [verts]

theorem claim_support {F : Graph V} {p : Finset V} {j : ℕ}
    (hu : Uniform F) (hf : IsG8Free F) (hj : 1 ≤ j) (hk : j ≤ 7)
    (h : Claim F p j) : p ⊆ verts F := by
  obtain ⟨S,hS,hs,hc⟩ := h
  have hv : j + 2 ≤ (verts S).card := by
    by_cases he : S.card = 1
    · obtain ⟨e,rfl⟩ := card_eq_one.mp he
      rw [verts_single, hu e (hS (mem_singleton_self _))]
      omega
    · rw [← hs]
      exact hf.1 S hS (by omega) (by omega)
  have he := eq_of_subset_of_card_le (show verts S ⊆ p ∪ verts S from subset_union_right)
    (hc.trans hv)
  exact Subset.trans (show p ⊆ verts S by rw [he]; exact subset_union_left) (verts_mono hS)

theorem claim_witness {F : Graph V} {p : Finset V} {j : ℕ}
    (hp : p.card = 2) (h : j ∈ claims F p) : Claim F p j := by
  rcases mem_claims.mp h with rfl | h
  · exact ⟨∅, empty_subset _, rfl, by simp [verts, hp]⟩
  · exact h.2

theorem combine_claims {A B : Graph V} {p : Finset V} {a b : ℕ}
    (hp : p.card = 2) (hd : Disjoint A B)
    (ha : Claim A p a) (hb : Claim B p b) : Claim (A ∪ B) p (a+b) := by
  obtain ⟨S,hS,hs,hx⟩ := ha
  obtain ⟨T,hT,ht,hy⟩ := hb
  refine ⟨S ∪ T, union_subset_union hS hT, ?_, ?_⟩
  · rw [card_union_of_disjoint (Disjoint.mono hS hT hd), hs, ht]
  · have h := card_union_add_card_inter (p ∪ verts S) (p ∪ verts T)
    have hle := card_le_card (show p ⊆ (p ∪ verts S) ∩ (p ∪ verts T) from
      subset_inter subset_union_left subset_union_left)
    rw [verts_union, show p ∪ (verts S ∪ verts T) = (p ∪ verts S) ∪ (p ∪ verts T) by
      ext z; simp only [mem_union]; tauto]
    omega

-- The index set can contain equal masks at different positions.
theorem minkowski_indexed {ι : Type} (I : Finset ι) (F : ι → Graph V)
    (a : ι → ℕ) (p : Finset V) (hp : p.card = 2)
    (hd : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (F i) (F k))
    (ha : ∀ i ∈ I, a i ∈ claims (F i) p) :
    Claim (I.biUnion F) p (∑ i ∈ I, a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simp, by simp [verts, hp]⟩
  | @insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have hI : I ⊆ insert i I := subset_insert _ _
    exact combine_claims hp ((disjoint_biUnion_right _ _ _).mpr fun k hk =>
      hd i (mem_insert_self _ _) k (hI hk) (by rintro rfl; contradiction))
      (claim_witness hp (ha i (mem_insert_self _ _)))
      (ih (fun j hj k hk => hd j (hI hj) k (hI hk)) (fun j hj => ha j (hI hj)))

theorem minkowski_aux {ι : Type} {G : Graph V} (hf : IsG8Free G)
    (I : Finset ι) (F : ι → Graph V) (a : ι → ℕ) (p : Finset V) (hp : p.card = 2)
    (hs : ∀ i ∈ I, F i ⊆ G)
    (hd : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (F i) (F k))
    (ha : ∀ i ∈ I, a i ∈ claims (F i) p) : (∑ i ∈ I, a i) ≠ 8 := by
  intro h
  have hh := minkowski_indexed I F a p hp hd ha
  rw [h] at hh
  obtain ⟨S,hS,he,hc⟩ := hh
  have h₁ := hf.2 S (Subset.trans hS (biUnion_subset.mpr hs)) he
  have h₂ := card_le_card (show verts S ⊆ p ∪ verts S from subset_union_right)
  omega

-- This is the least family generated by singletons and disjoint legal merges.
def Built (F : Graph V) :=
  ∀ T : Graph V → Prop, (∀ e, T {e}) →
    (∀ A B, T A → T B → Disjoint A B → R8 A B → T (A ∪ B)) → T F

def Partition (G : Graph V) (P : Parts V) :=
  P.biUnion id = G ∧ (∀ A ∈ P, A.Nonempty) ∧
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

def ClosedFor (r : Graph V → Graph V → Prop) (P : Parts V) :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ¬ r A B

def PhaseOne (G : Graph V) (P : Parts V) :=
  Partition G P ∧ (∀ A ∈ P, Built A) ∧ ClosedFor R8 P

def Matched (Q : Parts V) (X : Graph V) :=
  ∃ A ∈ Q, ∃ B ∈ Q, A ≠ B ∧ R2 A B ∧ X = A ∪ B

def PhaseTwo (G : Graph V) (Q P : Parts V) :=
  Partition G P ∧ (∀ X ∈ P, X ∈ Q ∨ Matched Q X) ∧ ClosedFor R2 (P ∩ Q)

theorem part_sub {G : Graph V} {P : Parts V} (h : Partition G P)
    {A : Graph V} (ha : A ∈ P) : A ⊆ G := by
  rw [← h.1]
  exact subset_biUnion_of_mem id ha

theorem merge_parts {G : Graph V} {P : Parts V} (h : Partition G P)
    {A B : Graph V} (ha : A ∈ P) (hb : B ∈ P) (hne : A ≠ B)
    (T : Graph V → Prop) (ht : ∀ X ∈ P, T X) (hm : T (A ∪ B)) :
    ∃ P' : Parts V, Partition G P' ∧ (∀ X ∈ P', T X) ∧ P'.card < P.card := by
  let L := (P.erase A).erase B
  have hl : ∀ X, X ∈ L ↔ X ≠ B ∧ X ≠ A ∧ X ∈ P := by
    intro X
    simp only [L, mem_erase]
  have he : P = insert A (insert B L) := by
    ext X
    simp only [mem_insert, hl]
    grind
  have hs : L ⊆ P := fun X hx => ((hl X).mp hx).2.2
  have hd : ∀ X ∈ L, Disjoint (A ∪ B) X := by
    intro X hx
    obtain ⟨hxb,hxa,hx'⟩ := (hl X).mp hx
    exact disjoint_union_left.mpr
      ⟨h.2.2 A ha X hx' (Ne.symm hxa), h.2.2 B hb X hx' (Ne.symm hxb)⟩
  refine ⟨insert (A ∪ B) L, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have hcov := h.1
    rw [he, biUnion_insert, biUnion_insert] at hcov
    rw [biUnion_insert]
    change (A ∪ B) ∪ L.biUnion id = G
    rw [union_assoc]
    exact hcov
  · intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (h.2.1 A ha).mono subset_union_left
    · exact h.2.1 X (hs hx)
  · intro X hx Y hy hxy
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact (hxy rfl).elim
    · exact hd _ hy
    · exact (hd _ hx).symm
    · exact h.2.2 _ (hs hx) _ (hs hy) hxy
  · intro X hx
    exact (mem_insert.mp hx).elim (fun heq => heq.symm ▸ hm) (fun hX => ht X (hs hX))
  · have h₁ := card_erase_add_one ha
    have h₂ : L.card + 1 = (P.erase A).card := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hb⟩)
    have h₃ := card_insert_le (A ∪ B) L
    omega

theorem min_partition {G : Graph V} (T : Graph V → Prop)
    (h : ∃ P : Parts V, Partition G P ∧ ∀ X ∈ P, T X) :
    ∃ P : Parts V, Partition G P ∧ (∀ X ∈ P, T X) ∧
      ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ¬ T (A ∪ B) := by
  classical
  let D := fun k => ∃ P : Parts V, Partition G P ∧ (∀ X ∈ P, T X) ∧ P.card = k
  have hd : ∃ k, D k := by
    obtain ⟨P,hp,ht⟩ := h
    exact ⟨_,P,hp,ht,rfl⟩
  obtain ⟨P,hp,ht,hk⟩ := Nat.find_spec hd
  refine ⟨P,hp,ht,?_⟩
  intro A ha B hb hne hm
  obtain ⟨P',hp',ht',hlt⟩ := merge_parts hp ha hb hne T ht hm
  exact Nat.find_min hd (hlt.trans_eq hk) ⟨P',hp',ht',rfl⟩

theorem phase_one_exists (G : Graph V) : ∃ Q, PhaseOne G Q := by
  have hi : ∃ P : Parts V, Partition G P ∧ ∀ X ∈ P, Built X := by
    refine ⟨G.image (fun e => {e}), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [image_biUnion]
      exact biUnion_singleton_eq_self
    · intro A ha
      obtain ⟨e,_,rfl⟩ := mem_image.mp ha
      exact singleton_nonempty _
    · intro A ha B hb hne
      obtain ⟨e,_,rfl⟩ := mem_image.mp ha
      obtain ⟨f,_,rfl⟩ := mem_image.mp hb
      exact disjoint_singleton_left.mpr fun h => hne (by rw [mem_singleton.mp h])
    · intro X hx
      obtain ⟨e,_,rfl⟩ := mem_image.mp hx
      exact fun _ hs _ => hs e
  obtain ⟨Q,hq,ht,hm⟩ := min_partition Built hi
  refine ⟨Q,hq,ht,?_⟩
  intro A ha B hb hne hr
  apply hm A ha B hb hne
  exact fun T hs hu => hu A B (ht A ha T hs hu) (ht B hb T hs hu) (hq.2.2 A ha B hb hne) hr

theorem phase_two_exists {G : Graph V} {Q : Parts V} (hq : PhaseOne G Q) :
    ∃ P, PhaseTwo G Q P := by
  obtain ⟨P,hp,ht,hm⟩ := min_partition (G := G) (fun X => X ∈ Q ∨ Matched Q X)
    ⟨Q,hq.1,fun _ hx => Or.inl hx⟩
  refine ⟨P,hp,ht,?_⟩
  intro A ha B hb hne hr
  obtain ⟨ha',haq⟩ := mem_inter.mp ha
  obtain ⟨hb',hbq⟩ := mem_inter.mp hb
  exact hm A ha' B hb' hne (Or.inr ⟨A,haq,B,hbq,hne,hr,rfl⟩)

theorem partition_aux (G : Graph V) : ∃ Q P, PhaseOne G Q ∧ PhaseTwo G Q P := by
  obtain ⟨Q,hq⟩ := phase_one_exists G
  obtain ⟨P,hp⟩ := phase_two_exists hq
  exact ⟨Q,P,hq,hp⟩

theorem low_mono {A B : Graph V} {p : Finset V} (hs : A ⊆ B)
    (hl : low (mask A p) = true) : low (mask B p) = true := by
  have liftClaim (j : ℕ) : Claim A p j → Claim B p j := by
    rintro ⟨S,hS,he,hv⟩
    exact ⟨S,Subset.trans hS hs,he,hv⟩
  exact (low_iff _ _).mpr (((low_iff _ _).mp hl).imp (liftClaim 1) (liftClaim 2))

-- No history of legal merges can cross a block boundary of a closed partition.
theorem contained_in_closed {G A : Graph V} {P : Parts V} (hp : PhaseOne G P)
    (ha : Built A) (hs : A ⊆ G) : ∃ X ∈ P, A ⊆ X := by
  refine ha (fun H => H ⊆ G → ∃ X ∈ P, H ⊆ X) ?_ ?_ hs
  · intro e he
    have h : e ∈ G := he (mem_singleton_self _)
    rw [← hp.1.1] at h
    obtain ⟨X,hx,hex⟩ := mem_biUnion.mp h
    exact ⟨X,hx,singleton_subset_iff.mpr hex⟩
  · rintro F H hF hH _ ⟨p,hp',hf,hh⟩ ht
    obtain ⟨X,hx,hfx⟩ := hF (Subset.trans subset_union_left ht)
    obtain ⟨Y,hy,hhy⟩ := hH (Subset.trans subset_union_right ht)
    have he : X = Y := by
      by_contra hn
      exact hp.2.2 X hx Y hy hn ⟨p,hp',low_mono hfx hf,low_mono hhy hh⟩
    subst Y
    exact ⟨X,hx,union_subset hfx hhy⟩

theorem phase_one_refines {G : Graph V} {P Q : Parts V} (hp : PhaseOne G P)
    (hq : PhaseOne G Q) : P ⊆ Q := by
  intro A ha
  obtain ⟨B,hb,hab⟩ := contained_in_closed hq (hp.2.1 A ha) (part_sub hp.1 ha)
  obtain ⟨X,hx,hbx⟩ := contained_in_closed hp (hq.2.1 B hb) (part_sub hq.1 hb)
  have he : A = X := by
    by_contra hn
    obtain ⟨e,he⟩ := hp.1.2.1 A ha
    exact disjoint_left.mp (hp.1.2.2 A ha X hx hn) he (hbx (hab he))
  subst X
  rw [Subset.antisymm hab hbx]
  exact hb

theorem phase_one_unique {G : Graph V} {P Q : Parts V} (hp : PhaseOne G P)
    (hq : PhaseOne G Q) : P = Q :=
  Subset.antisymm (phase_one_refines hp hq) (phase_one_refines hq hp)

end BESPi8
