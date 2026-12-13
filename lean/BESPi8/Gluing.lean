module

public import BESPi8.RowCheck

@[expose] public section

namespace BESPi8
open Finset

-- A pair of substitutions maps the two rooted graphs into a common labelled copy.
abbrev Link := ℕ × ℕ × ℕ
def substAt (r x : ℕ) := (r >>> (4*x)) % 16

def linkOK (book : List ℕ) (a b : Anchor) (flip : Bool) (z : Link) : Bool :=
  let u := a.2.2.1
  let v := a.2.2.2
  let f := substAt z.2.1
  let g := substAt z.2.2
  decide (z.1 ∈ book) &&
    decide (f u = g (if flip then b.2.2.2 else b.2.2.1)) &&
    decide (f v = g (if flip then b.2.2.1 else b.2.2.2)) &&
    decide ((graphOf z.1).card = (graphOf a.1).card + (graphOf b.1).card) &&
    decide (relabel f (graphOf a.1) ∪ relabel g (graphOf b.1) = graphOf z.1)

def zipCheck {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: l, b :: r => f a b && zipCheck f l r
  | _, _ => false

theorem zip_sound {α β : Type} {f : α → β → Bool} {l : List α} {r : List β}
    (h : zipCheck f l r = true) (x : α) (hx : x ∈ l) : ∃ y, f x y = true := by
  induction l generalizing r with
  | nil => contradiction
  | cons a l ih =>
    cases r with
    | nil => simp [zipCheck] at h
    | cons b r =>
      rw [zipCheck,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | ht
      · exact ⟨b,h.1⟩
      · exact ih h.2 ht

def grid (book : List ℕ) (roots : List Anchor) (plans : List (List (Link × Link))) :=
  zipCheck (fun (a : Anchor) (ws : List (Link × Link)) =>
    zipCheck (fun (b : Anchor) (z : Link × Link) => linkOK book a b false z.1 && linkOK book a b true z.2)
      (roots.filter fun b => rule a.2.1 b.2.1) ws) roots plans

def Covered (book : List ℕ) (roots : List Anchor) :=
  ∀ a ∈ roots, ∀ b ∈ roots, rule a.2.1 b.2.1 = true →
    ∀ flip, ∃ z, linkOK book a b flip z = true

theorem grid_sound {book : List ℕ} {roots : List Anchor} {plans : List (List (Link × Link))}
    (h : grid book roots plans = true) : Covered book roots := by
  intro a ha b hb hr flip
  unfold grid at h
  obtain ⟨ws,hw⟩ := zip_sound h a ha
  obtain ⟨z,hz⟩ := zip_sound hw b (List.mem_filter.mpr ⟨hb,hr⟩)
  rw [Bool.and_eq_true] at hz
  cases flip
  · exact ⟨_,hz.1⟩
  · exact ⟨_,hz.2⟩

theorem active_of_rule {s t : ℕ} (hr : rule s t = true) :
    (active s = true ∧ s ≠ 0) ∧ (active t = true ∧ t ≠ 0) := by
  simp only [rule,active,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hr ⊢
  grind

variable {V : Type} [DecidableEq V] {G A B : Graph V} {C D : List ℕ} {roots : List Anchor}

theorem supports_active {p : Finset V} (hu : Uniform A) (hf : IsG8Free A)
    (hn : mask A p ≠ 0) : p ⊆ verts A := by
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hn
  simp only [mask,encode,bit_pack,List.mem_range,decide_eq_true_eq,mem_claims] at hi
  exact claim_support hu hf (j := i+1) (by omega) (by omega)
    ((hi.2.resolve_left (by omega)).2)

theorem rooted_copy {p : Finset V} (hc : ∀ c ∈ C, BaseResult roots c)
    (ho : Occurs C A) (hp : p.card = 2) (hs : p ⊆ verts A) (ha : active (mask A p) = true) :
    (verts A).card = A.card + 2 ∧
    ∃ (c : ℕ) (f : V → ℕ), relabel f A = graphOf c ∧ (graphOf c).card = A.card ∧
      (p.image f).card = 2 ∧ anchor c (mask A p) (p.image f) ∈ roots := by
  obtain ⟨c,hc',f,hf,he⟩ := ho
  have hq : (p.image f).card = 2 := (card_image_of_injOn (restrict_label hf hs)).trans hp
  have hv : verts (graphOf c) = (verts A).image f := by rw [← he,verts_label]
  have hm : (graphOf c).card = A.card := by rw [← he,label_card hf]
  have hl : mask (graphOf c) (p.image f) = mask A p := by rw [← he,label_mask hf hs]
  have hi : p.image f ∈ (verts (graphOf c)).powersetCard 2 :=
    mem_powersetCard.mpr ⟨by rw [hv]; exact image_subset_image hs,hq⟩
  have hh := (hc c hc').2.2.2 _ hi
  rw [hl] at hh
  obtain ⟨ht,hr⟩ := hh ha
  rw [hv,card_image_of_injOn hf,hm] at ht
  exact ⟨ht,c,f,he,hm,hq,hr⟩

omit [DecidableEq V] in
theorem align_pair {p : Finset V} {f g : V → ℕ} (hp : p.card = 2)
    (hf : (p.image f).card = 2) (hg : (p.image g).card = 2) :
    ∃ flip : Bool, ∀ (u v : ℕ → ℕ),
      u (leftEnd (p.image f)) = v (if flip then rightEnd (p.image g) else leftEnd (p.image g)) →
      u (rightEnd (p.image f)) = v (if flip then leftEnd (p.image g) else rightEnd (p.image g)) →
      ∀ x ∈ p, u (f x) = v (g x) := by
  classical
  have h₁ := endpoints hf
  have h₂ := endpoints hg
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp hp
  have orient (a : V → ℕ) (h : (({x,y} : Finset V).image a).card = 2)
      (he : ({x,y} : Finset V).image a =
        {leftEnd (({x,y} : Finset V).image a),rightEnd (({x,y} : Finset V).image a)}) :
      let q := ({x,y} : Finset V).image a
      (a x = leftEnd q ∧ a y = rightEnd q) ∨ (a y = leftEnd q ∧ a x = rightEnd q) := by
    have hne : a x ≠ a y := by
      rw [image_insert,image_singleton,card_pair_eq_two_iff] at h
      exact h
    have hs (z : V) (hz : z ∈ ({x,y} : Finset V)) :
        a z = leftEnd (({x,y} : Finset V).image a) ∨
        a z = rightEnd (({x,y} : Finset V).image a) := by
      have ht := mem_image_of_mem a hz
      rw [he, mem_insert, mem_singleton] at ht
      exact ht
    have hx := hs x (by simp)
    have hy := hs y (by simp)
    dsimp only
    grind
  rcases orient f hf h₁ with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;>
    rcases orient g hg h₂ with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · refine ⟨false,?_⟩
    simp only [Bool.false_eq_true,↓reduceIte,mem_insert,mem_singleton]
    grind
  · refine ⟨true,?_⟩
    simp only [↓reduceIte,mem_insert,mem_singleton]
    grind
  · refine ⟨true,?_⟩
    simp only [↓reduceIte,mem_insert,mem_singleton]
    grind
  · refine ⟨false,?_⟩
    simp only [Bool.false_eq_true,↓reduceIte,mem_insert,mem_singleton]
    grind

def ExactOverlap (E : Graph V) :=
  ∀ F ⊆ E, ∀ H ⊆ E, Disjoint F H → (verts F).card = F.card + 2 →
    (verts H).card = H.card + 2 → sizeOK (F.card + H.card) →
    ∀ p : Finset V, p.card = 2 → p ⊆ verts F → p ⊆ verts H → verts F ∩ verts H = p

theorem ordered_gluing (hc : ∀ c ∈ C, BaseResult roots c) (hd : ∀ d ∈ D, SecondResult d)
    (hk : Covered D roots) (hu : Uniform G) (hf : IsG8Free G) (hover : ExactOverlap G)
    (ha : A ⊆ G) (hb : B ⊆ G)
    (hdis : Disjoint A B) (oa : Occurs C A) (ob : Occurs C B)
    (p : Finset V) (hp : p.card = 2) (hr : rule (mask A p) (mask B p) = true) :
    Occurs D (A ∪ B) := by
  obtain ⟨⟨h₁,n₁⟩,⟨h₂,n₂⟩⟩ := active_of_rule hr
  have hpa := supports_active (fun e he => hu e (ha he)) (free_sub hf ha) n₁
  have hpb := supports_active (fun e he => hu e (hb he)) (free_sub hf hb) n₂
  obtain ⟨ta,c,f,ef,cf,pf,rf⟩ := rooted_copy hc oa hp hpa h₁
  obtain ⟨tb,d,g,eg,cg,pg,rg⟩ := rooted_copy hc ob hp hpb h₂
  obtain ⟨flip,hflip⟩ := align_pair hp pf pg
  obtain ⟨z,hz⟩ := hk _ rf _ rg hr flip
  simp only [linkOK, Bool.and_eq_true, decide_eq_true_eq] at hz
  simp only [anchor] at hz
  obtain ⟨⟨⟨⟨hz',hl⟩,hr'⟩,hm⟩,he⟩ := hz
  rw [cf,cg] at hm
  have hsize := (hd _ hz').2.2.1
  rw [hm] at hsize
  have hi := hover A ha B hb hdis ta tb hsize p hp hpa hpb
  rw [← ef,← eg,relabel_comp,relabel_comp] at he
  refine ⟨z.1,hz',glue_labels ?_ he ?_⟩
  · rw [hi]
    exact hflip _ _ hl hr'
  · have hv := card_union_add_card_inter (verts A) (verts B)
    rw [hi,hp] at hv
    rw [verts_union,(hd _ hz').2.1,hm]
    omega

theorem matched_copy (hc : ∀ c ∈ C, BaseResult roots c) (hd : ∀ d ∈ D, SecondResult d)
    (hk : Covered D roots) (hu : Uniform G) (hf : IsG8Free G) (hover : ExactOverlap G)
    {Q : Parts V} (hq : PhaseOne G Q) (ho : ∀ F ∈ Q, Occurs C F)
    (X : Graph V) (hx : Matched Q X) : Occurs D X := by
  obtain ⟨A,ha,B,hb,hn,⟨p,hp,hr⟩,rfl⟩ := hx
  have hdis := hq.1.2.2 _ ha _ hb hn
  rcases Bool.or_eq_true_iff.mp hr with h | h
  · exact ordered_gluing hc hd hk hu hf hover (part_sub hq.1 ha) (part_sub hq.1 hb)
      hdis (ho _ ha) (ho _ hb) p hp h
  · rw [union_comm]
    exact ordered_gluing hc hd hk hu hf hover (part_sub hq.1 hb) (part_sub hq.1 ha)
      hdis.symm (ho _ hb) (ho _ ha) p hp h

end BESPi8
