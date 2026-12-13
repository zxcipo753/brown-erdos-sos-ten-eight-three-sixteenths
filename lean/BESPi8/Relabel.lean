module

public import BESPi8.SubsetTable

@[expose] public section

namespace BESPi8
open Finset

-- A code stores n and m in its low two base-32 digits, then the triples in order.
def orderOfRow (c : ℕ) := c % 32
def edgeCount (c : ℕ) := (c >>> 5) % 32
def rowEdges (c : ℕ) : Edges :=
  (List.range (edgeCount c)).map fun i =>
    let t := c >>> (10+15*i)
    {t % 32, (t >>> 5) % 32, (t >>> 10) % 32}

def graphOf (c : ℕ) : Graph ℕ := (rowEdges c).toFinset

variable {V : Type} [DecidableEq V] {F H : Graph V} {f : V → ℕ}

def relabel (g : V → ℕ) (E : Graph V) : Graph ℕ := E.image (Finset.image g)

def Occurs (book : List ℕ) (E : Graph V) :=
  ∃ c ∈ book, ∃ g : V → ℕ, Set.InjOn g (verts E) ∧ relabel g E = graphOf c

def CatalogueHyp (book : List ℕ) (G : Graph V) :=
  ∃ Q, PhaseOne G Q ∧ ∀ F ∈ Q, Occurs book F

theorem verts_label (g : V → ℕ) (E : Graph V) :
    verts (relabel g E) = (verts E).image g := by
  simp only [verts,relabel,image_biUnion,biUnion_image,id_eq]

theorem restrict_label {p : Finset V} (h : Set.InjOn f (verts F)) (hp : p ⊆ verts F) :
    Set.InjOn f p := fun _ hx _ hy => h (hp hx) (hp hy)

theorem label_inj (h : Set.InjOn f (verts F)) :
    Set.InjOn (Finset.image f) (F : Set (Finset V)) := by
  intro a ha b hb e
  exact (image_eq_image_iff_of_injOn h (subset_biUnion_of_mem id ha)
    (subset_biUnion_of_mem id hb)).mp e

theorem label_card (h : Set.InjOn f (verts F)) : (relabel f F).card = F.card :=
  card_image_of_injOn (label_inj h)

theorem label_claim {p : Finset V} (h : Set.InjOn f (verts F)) (hp : p ⊆ verts F) (j : ℕ) :
    Claim (relabel f F) (p.image f) j ↔ Claim F p j := by
  have he (S : Graph V) (hs : S ⊆ F) :
      (p.image f ∪ verts (relabel f S)).card = (p ∪ verts S).card := by
    rw [verts_label, ← image_union]
    exact card_image_of_injOn (restrict_label h (show p ∪ verts S ⊆ verts F from
      union_subset hp (verts_mono hs)))
  constructor
  · rintro ⟨T,ht,hc,hv⟩
    obtain ⟨S,hs,heq⟩ := subset_image_iff.mp ht
    change relabel f S = T at heq
    subst T
    rw [label_card (restrict_label h (verts_mono hs))] at hc
    rw [he S hs] at hv
    exact ⟨S,hs,hc,hv⟩
  · rintro ⟨S,hs,hc,hv⟩
    exact ⟨relabel f S,image_subset_image hs,(label_card (restrict_label h (verts_mono hs))).trans hc,
      (he S hs).trans_le hv⟩

theorem label_mask {p : Finset V} (h : Set.InjOn f (verts F)) (hp : p ⊆ verts F) :
    mask (relabel f F) (p.image f) = mask F p := by
  unfold mask
  apply congrArg encode
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,mem_claims,label_claim h hp]

theorem transport {R : Type} [Semiring R] [Preorder R] (h : Set.InjOn f (verts F)) (w : ℕ → R) (K : R)
    (hb : LocalBound w K (relabel f F)) : LocalBound w K F := by
  have he : (verts (relabel f F)).powersetCard 2 =
      ((verts F).powersetCard 2).image (Finset.image f) := by
    rw [verts_label]
    ext p
    rw [mem_powersetCard,mem_image]
    constructor
    · rintro ⟨hs,hc⟩
      obtain ⟨q,hq,rfl⟩ := subset_image_iff.mp hs
      rw [card_image_of_injOn (restrict_label h hq)] at hc
      exact ⟨q,mem_powersetCard.mpr ⟨hq,hc⟩,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hq
      exact ⟨image_subset_image hs,(card_image_of_injOn (restrict_label h hs)).trans hc⟩
  have hi : Set.InjOn (Finset.image f) ((verts F).powersetCard 2) := by
    intro p hp q hq hpq
    exact (image_eq_image_iff_of_injOn h (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hq).1).mp hpq
  unfold LocalBound at hb ⊢
  rw [label_card h, he, sum_image hi] at hb
  exact hb.trans_eq (sum_congr rfl (fun _ hp => congrArg w (label_mask h (mem_powersetCard.mp hp).1)))

theorem transport_book {R : Type} [Semiring R] [Preorder R] {book : List ℕ} {w : ℕ → R} {K : R}
    (hb : ∀ c ∈ book, LocalBound w K (graphOf c))
    (ho : Occurs book F) : LocalBound w K F := by
  obtain ⟨c,hc,g,hg,he⟩ := ho
  exact transport hg w K (by rw [he]; exact hb c hc)

omit [DecidableEq V] in
theorem relabel_comp (g : ℕ → ℕ) (a : V → ℕ) (E : Graph V) :
    relabel g (relabel a E) = relabel (g ∘ a) E := by
  unfold relabel
  rw [image_image]
  exact image_congr (fun _ _ => image_image)

theorem relabel_congr {g : V → ℕ} (h : ∀ x ∈ verts F, f x = g x) :
    relabel f F = relabel g F := by
  apply image_congr
  intro e he
  apply image_congr
  intro x hx
  exact h x (mem_biUnion.mpr ⟨e,he,hx⟩)

-- Only the equality on the common pair needs checking. The number of vertices
-- of the target forces the resulting labelling to be injective on the support.
theorem glue_labels {a b : V → ℕ} {C : Graph ℕ}
    (h : ∀ x ∈ verts F ∩ verts H, a x = b x)
    (hc : relabel a F ∪ relabel b H = C)
    (hv : (verts (F ∪ H)).card = (verts C).card) :
    ∃ g : V → ℕ, Set.InjOn g (verts (F ∪ H)) ∧ relabel g (F ∪ H) = C := by
  let g := fun x => if x ∈ verts F then a x else b x
  have hf : relabel g F = relabel a F := relabel_congr (fun _ hx => ite_eq_left hx)
  have hh : relabel g H = relabel b H := by
    apply relabel_congr
    intro x hx
    by_cases hx' : x ∈ verts F
    · exact (ite_eq_left hx').trans (h x (mem_inter.mpr ⟨hx',hx⟩))
    · exact ite_eq_right hx'
  have he : relabel g (F ∪ H) = C := by
    rw [show relabel g (F ∪ H) = relabel g F ∪ relabel g H from image_union _ _, hf, hh, hc]
  refine ⟨g,card_image_iff.mp ?_,he⟩
  rw [← verts_label, he, hv]

end BESPi8
