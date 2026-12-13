module

public import BESPi8.CertCore

@[expose] public section

namespace BESPi8
open Finset

-- Column i represents one edge subset. Splitting on the head edge doubles the width.
abbrev Edges := List (Finset ℕ)

def width (es : Edges) := 2 ^ es.length
def ones (w : ℕ) := (1 <<< w : ℕ) - 1

theorem ones_bit (w i : ℕ) : (ones w).testBit i = true ↔ i < w := by
  simp [ones, Nat.shiftLeft_eq]

theorem width_cons (e : Finset ℕ) (es : Edges) :
    width (e :: es) = width es + width es := by
  simp [width,pow_succ,Nat.mul_two]

def hit : Edges → (Finset ℕ → Bool) → ℕ
  | [], _ => 0
  | e :: es, p =>
    let w := width es
    let v := hit es p &&& ones w
    v ||| ((if p e then ones w else v) <<< w)

def Represents (es : Edges) (i : ℕ) (S : Graph ℕ) :=
  i < width es ∧ S ⊆ es.toFinset ∧ ∀ p : Finset ℕ → Bool,
    (hit es p).testBit i = true ↔ ∃ e ∈ S, p e = true

theorem rep_nil : Represents [] 0 ∅ := by simp [Represents,width,hit]

theorem rep_lo {es : Edges} {i : ℕ} {S : Graph ℕ} (h : Represents es i S)
    (e : Finset ℕ) : Represents (e :: es) i S := by
  obtain ⟨hi,hs,hp⟩ := h
  refine ⟨by rw [width_cons]; omega, ?_, fun p => ?_⟩
  · rw [List.toFinset_cons]
    exact Subset.trans hs (subset_insert _ _)
  · simp only [hit, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hp, ones_bit]
    grind

theorem rep_hi {es : Edges} {i : ℕ} {S : Graph ℕ} (h : Represents es i S)
    (e : Finset ℕ) : Represents (e :: es) (i + width es) (insert e S) := by
  obtain ⟨hi,hs,hp⟩ := h
  refine ⟨by rw [width_cons]; omega, ?_, fun p => ?_⟩
  · rw [List.toFinset_cons]
    exact insert_subset_insert _ hs
  · cases he : p e <;>
      simp only [hit, he, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Nat.add_sub_cancel, hp, ones_bit, mem_insert] <;> grind

theorem rep_of_index (es : Edges) (i : ℕ) (hi : i < width es) :
    ∃ S, Represents es i S := by
  induction es generalizing i with
  | nil =>
    have he : i = 0 := by simpa [width] using hi
    subst i
    exact ⟨_,rep_nil⟩
  | cons e es ih =>
    rw [width_cons] at hi
    by_cases h : i < width es
    · obtain ⟨S,hs⟩ := ih i h
      exact ⟨_,rep_lo hs e⟩
    · obtain ⟨S,hs⟩ := ih (i - width es) (by omega)
      exact ⟨insert e S,by simpa only [Nat.sub_add_cancel (le_of_not_gt h)] using rep_hi hs e⟩

theorem index_of_sub (es : Edges) (S : Graph ℕ) (hs : S ⊆ es.toFinset) :
    ∃ i, Represents es i S := by
  induction es generalizing S with
  | nil =>
    have he : S = ∅ := by simpa using hs
    subst S
    exact ⟨_,rep_nil⟩
  | cons e es ih =>
    rw [List.toFinset_cons] at hs
    by_cases he : e ∈ S
    · obtain ⟨i,hi⟩ := ih (S.erase e) (fun x hx =>
        (mem_insert.mp (hs (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1)
      exact ⟨i + width es,by simpa only [insert_erase he] using rep_hi hi e⟩
    · obtain ⟨i,hi⟩ := ih S (fun x hx => (mem_insert.mp (hs hx)).resolve_left
        (by rintro rfl; contradiction))
      exact ⟨_,rep_lo hi e⟩

-- Entry j contains the columns in which at most j events hold. Carry the
-- preceding entry of the old row, with a zero just before the first entry.
def stepAtMost (nb b : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, prev => ((nb &&& d) ||| (b &&& prev)) :: stepAtMost nb b ds d

def atMostTable (w k : ℕ) : List ℕ → List ℕ
  | [] => List.replicate (k+1) (ones w)
  | b :: bs => stepAtMost (ones w ^^^ b) b (atMostTable w k bs) 0

def tableAt (ds : List ℕ) (j : ℕ) := ds[j]?.getD 0

theorem stepAtMost_length (nb b : ℕ) (ds : List ℕ) (prev : ℕ) :
    (stepAtMost nb b ds prev).length = ds.length := by
  induction ds generalizing prev with
  | nil => rfl
  | cons d ds ih => rw [stepAtMost, List.length_cons, ih, List.length_cons]

theorem atMostTable_length (w k : ℕ) (bs : List ℕ) :
    (atMostTable w k bs).length = k + 1 := by
  induction bs with
  | nil => rw [atMostTable, List.length_replicate]
  | cons b bs ih => rw [atMostTable, stepAtMost_length, ih]

theorem stepAtMost_at (nb b : ℕ) (ds : List ℕ) (prev j : ℕ) (hj : j < ds.length) :
    tableAt (stepAtMost nb b ds prev) j =
      (nb &&& tableAt ds j) ||| (b &&& (if j = 0 then prev else tableAt ds (j-1))) := by
  induction ds generalizing prev j with
  | nil => simp at hj
  | cons d ds ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change tableAt (stepAtMost nb b ds d) j = _
      rw [ih d j (Nat.lt_of_succ_lt_succ hj)]
      cases j <;> rfl

-- Increasing the cutoff leaves every previously computed entry unchanged.
theorem atMostTable_agree (w k r : ℕ) (bs : List ℕ) (j : ℕ) (hk : j ≤ k) (hr : j ≤ r) :
    tableAt (atMostTable w k bs) j = tableAt (atMostTable w r bs) j := by
  induction bs generalizing j with
  | nil =>
    have lk : j < k+1 := Nat.lt_succ_of_le hk
    have lr : j < r+1 := Nat.lt_succ_of_le hr
    simp only [atMostTable, tableAt, List.getElem?_replicate_of_lt lk,
      List.getElem?_replicate_of_lt lr]
  | cons b bs ih =>
    have lk : j < (atMostTable w k bs).length := by rw [atMostTable_length]; omega
    have lr : j < (atMostTable w r bs).length := by rw [atMostTable_length]; omega
    rw [atMostTable, atMostTable, stepAtMost_at _ _ _ _ _ lk, stepAtMost_at _ _ _ _ _ lr,
      ih j hk hr, ih (j-1) (by omega) (by omega)]

def atMost {α : Type} (w : ℕ) (v : α → ℕ) (l : List α) (j : ℕ) :=
  tableAt (atMostTable w j (l.map v)) j

theorem atMostTable_at {α : Type} (w : ℕ) (v : α → ℕ) (l : List α) {k j : ℕ}
    (hj : j ≤ k) : tableAt (atMostTable w k (l.map v)) j = atMost w v l j :=
  atMostTable_agree w k j _ j hj le_rfl

theorem atMost_nil {α : Type} (w : ℕ) (v : α → ℕ) (j : ℕ) :
    atMost w v [] j = ones w := by
  have hj : j < j+1 := Nat.lt_succ_self j
  simp only [atMost, List.map_nil, atMostTable, tableAt,
    List.getElem?_replicate_of_lt hj, Option.getD_some]

theorem atMost_cons {α : Type} (w : ℕ) (v : α → ℕ) (a : α) (l : List α) (j : ℕ) :
    atMost w v (a :: l) j = ((ones w ^^^ v a) &&& atMost w v l j) |||
      (v a &&& (if j = 0 then 0 else atMost w v l (j-1))) := by
  have hj : j < (atMostTable w j (l.map v)).length := by rw [atMostTable_length]; omega
  rw [atMost, List.map_cons, atMostTable, stepAtMost_at _ _ _ _ _ hj,
    atMostTable_at w v l (Nat.le_refl j), atMostTable_at w v l (Nat.sub_le j 1)]

theorem atMost_bit {α : Type} [DecidableEq α] {w i : ℕ} (hi : i < w)
    (v : α → ℕ) (l : List α) (hl : l.Nodup) (j : ℕ) :
    (atMost w v l j).testBit i = true ↔
      (l.toFinset.filter fun x => (v x).testBit i = true).card ≤ j := by
  induction l generalizing j with
  | nil => simp [atMost_nil,ones_bit,hi]
  | cons a l ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hl
    have hn : a ∉ l.toFinset.filter (fun x => (v x).testBit i = true) := by simp [ha]
    have ho := (ones_bit w i).mpr hi
    rw [atMost_cons, List.toFinset_cons, filter_insert]
    cases ha' : (v a).testBit i <;> cases j <;>
      simp [Nat.testBit_xor,ho,ha',card_insert_of_notMem hn,ih hnd]

def selected (es : Edges) (e : Finset ℕ) := hit es (fun t => decide (e = t))
def incident (es : Edges) (x : ℕ) := hit es (fun e => decide (x ∈ e))
def ec (es : Edges) := atMost (width es) (selected es) es
def vc (n : ℕ) (es : Edges) := atMost (width es) (incident es) (List.range n)

theorem ec_bit {es : Edges} {i : ℕ} {S : Graph ℕ} (h : Represents es i S)
    (hd : es.Nodup) (j : ℕ) : (ec es j).testBit i = true ↔ S.card ≤ j := by
  rw [ec, atMost_bit h.1 _ _ hd]
  have he : (es.toFinset.filter fun x => (selected es x).testBit i = true) = S := by
    ext e
    simp only [mem_filter,selected,h.2.2,decide_eq_true_eq]
    exact ⟨fun ⟨_,t,ht,he⟩ => he.symm ▸ ht, fun he => ⟨h.2.1 he,e,he,rfl⟩⟩
  rw [he]

theorem inc_bit {es : Edges} {i : ℕ} {S : Graph ℕ} (h : Represents es i S)
    (x : ℕ) : (incident es x).testBit i = true ↔ x ∈ verts S := by
  simp only [incident,h.2.2,decide_eq_true_eq,verts,mem_biUnion,id_eq]

theorem vc_bit {n : ℕ} {es : Edges} {i : ℕ} {S : Graph ℕ} (h : Represents es i S)
    (hv : verts es.toFinset = range n) (j : ℕ) :
    (vc n es j).testBit i = true ↔ (verts S).card ≤ j := by
  rw [vc, atMost_bit h.1 _ _ List.nodup_range]
  have hm := verts_mono h.2.1
  rw [hv] at hm
  have he : ((List.range n).toFinset.filter fun x => (incident es x).testBit i = true) =
      verts S := by
    ext x
    rw [List.toFinset_range, mem_filter, inc_bit h]
    exact and_iff_right_of_imp (fun hx => hm hx)
  rw [he]

-- Restrict to j-edge subsets spanning at most k vertices. The final mask keeps
-- higher bits out even if the predicate for an individual column is complemented.
def slab (n : ℕ) (es : Edges) (j k : ℕ) :=
  (ones (width es) &&& ec es j) &&& (ones (width es) ^^^ ec es (j-1)) &&& vc n es k

theorem slab_bit {n : ℕ} {es : Edges} {i j : ℕ} {S : Graph ℕ} (h : Represents es i S)
    (hd : es.Nodup) (hv : verts es.toFinset = range n) (hj : 1 ≤ j) (k : ℕ) :
    (slab n es j k).testBit i = true ↔ S.card = j ∧ (verts S).card ≤ k := by
  have ho := (ones_bit _ _).mpr h.1
  have he := ec_bit h hd (j-1)
  cases hb : (ec es (j-1)).testBit i <;>
    simp only [slab,Nat.testBit_and,Nat.testBit_xor,ho,hb,Bool.and_eq_true,
      ec_bit h hd,vc_bit h hv] <;> grind

theorem slab_range {n i j k : ℕ} {es : Edges}
    (h : (slab n es j k).testBit i = true) : i < width es := by
  simp only [slab,Nat.testBit_and,Bool.and_eq_true,ones_bit] at h
  exact h.1.1.1

def freeTest (n : ℕ) (es : Edges) : Bool :=
  (List.range 8).all fun t =>
    slab n es (t+1) (if t = 7 then 10 else t+2) == 0

theorem free_sound {n : ℕ} {es : Edges} (hd : es.Nodup) (hv : verts es.toFinset = range n)
    (hf : freeTest n es = true) : IsG8Free es.toFinset := by
  have aux : ∀ S ⊆ es.toFinset, ∀ t < 8, S.card = t+1 →
      (if t = 7 then 10 else t+2) < (verts S).card := by
    intro S hs t ht he
    obtain ⟨i,hi⟩ := index_of_sub _ _ hs
    have h := List.all_eq_true.mp hf t (List.mem_range.mpr ht)
    have hz : slab n es (t+1) (if t = 7 then 10 else t+2) = 0 := by
      exact eq_of_beq h
    by_contra! hle
    have ha := (slab_bit hi hd hv (j := t+1) (by omega) _).mpr ⟨he,hle⟩
    rw [hz, Nat.zero_testBit] at ha
    contradiction
  constructor
  · intro S hs h₁ h₂
    have h := aux S hs (S.card-1) (by omega) (by omega)
    split at h <;> omega
  · intro S hs he
    exact aux S hs 7 (by decide) he

def pairTest (n : ℕ) (es : Edges) (x y j : ℕ) :=
  decide ((slab n es j (j+2) &&& incident es x &&& incident es y) ≠ 0)

theorem pairTest_iff {n : ℕ} {es : Edges} (hd : es.Nodup) (hv : verts es.toFinset = range n)
    (hu : Uniform es.toFinset) (hf : IsG8Free es.toFinset)
    (x y j : ℕ) (hj : 1 ≤ j) (hk : j ≤ 7) :
    pairTest n es x y j = true ↔ Claim es.toFinset {x,y} j := by
  rw [pairTest,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h
    simp only [Nat.testBit_and,Bool.and_eq_true] at hi
    obtain ⟨S,hs⟩ := rep_of_index es i (slab_range hi.1.1)
    obtain ⟨he,hv'⟩ := (slab_bit hs hd hv hj _).mp hi.1.1
    have hp : ({x,y} : Finset ℕ) ⊆ verts S := insert_subset ((inc_bit hs _).mp hi.1.2)
      (singleton_subset_iff.mpr ((inc_bit hs _).mp hi.2))
    exact ⟨S,hs.2.1,he,by rw [union_eq_right.mpr hp]; exact hv'⟩
  · rintro ⟨S,hs,he,hv'⟩ heq
    obtain ⟨i,hi⟩ := index_of_sub _ _ hs
    have hp := claim_support (F := S) (p := {x,y}) (fun e h => hu e (hs h))
      (free_sub hf hs) hj hk ⟨S,Subset.rfl,he,hv'⟩
    rw [union_eq_right.mpr hp] at hv'
    have h₁ := (slab_bit hi hd hv hj _).mpr ⟨he,hv'⟩
    have h₂ := (inc_bit hi x).mpr (hp (by simp))
    have h₃ := (inc_bit hi y).mpr (hp (by simp))
    have hb := congrArg (fun s : ℕ => s.testBit i) heq
    simp [h₁,h₂,h₃] at hb

def rightEnd (p : Finset ℕ) := p.sup id
def leftEnd (p : Finset ℕ) := (∑ x ∈ p, x) - rightEnd p

theorem endpoints {p : Finset ℕ} (hp : p.card = 2) :
    p = {leftEnd p,rightEnd p} := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hp
  have hh : rightEnd {x,y} = max x y := by
    exact (sup_insert (s := {y}) (b := x) (f := id)).trans
      (congrArg (fun v : ℕ => max x v) (sup_singleton (b := y) (f := id)))
  have hl : leftEnd {x,y} = x+y-max x y := by
    rw [leftEnd,hh,sum_insert (by simpa using hxy),sum_singleton]
  rw [hh,hl]
  rcases le_total x y with h | h
  · rw [max_eq_right h,Nat.add_sub_cancel]
  · rw [max_eq_left h,Nat.add_sub_cancel_left,pair_comm]

def computed (n : ℕ) (es : Edges) (p : Finset ℕ) :=
  encode (pairTest n es (leftEnd p) (rightEnd p))

theorem computed_eq {n : ℕ} {es : Edges} (hd : es.Nodup) (hv : verts es.toFinset = range n)
    (hu : Uniform es.toFinset) (hf : IsG8Free es.toFinset) {p : Finset ℕ} (hp : p.card = 2) :
    computed n es p = mask es.toFinset p := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [computed, mask, encode, bit_pack, List.mem_range, decide_eq_true_eq, mem_claims]
  by_cases hi : i < 7
  · have h := pairTest_iff hd hv hu hf (leftEnd p) (rightEnd p) (i+1) (by omega) (by omega)
    rw [← endpoints hp] at h
    grind
  · exact iff_of_false (fun h => hi h.1) (fun h => hi h.1)

-- The executable columns use either positions or triples. Mapping to edges
-- below is only needed to relate them to the subset representation.
abbrev RawEdge := ℕ × ℕ × ℕ
def edgeSet (e : RawEdge) : Finset ℕ := {e.1, e.2.1, e.2.2}

def hitRaw {α : Type} : List α → (α → Bool) → ℕ
  | [], _ => 0
  | e :: es, p =>
    let w := 2 ^ es.length
    let v := hitRaw es p &&& ones w
    v ||| ((if p e then ones w else v) <<< w)

theorem hitRaw_map {α : Type} (ts : List α) (f : α → Finset ℕ)
    (p : α → Bool) (q : Finset ℕ → Bool) (h : ∀ t ∈ ts, p t = q (f t)) :
    hitRaw ts p = hit (ts.map f) q := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have he := h t List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [hitRaw, List.map_cons, hit, width, List.length_map, he, ht]

-- As in rep_hi the head is the high bit, so position i tests bit m-1-i.
def selectedIdx (m i : ℕ) := hitRaw (List.range m) (fun r => i == r)
def incidentRaw (ts : List RawEdge) (x : ℕ) :=
  hitRaw ts (fun t => x == t.1 || x == t.2.1 || x == t.2.2)

theorem incidentRaw_eq (ts : List RawEdge) (x : ℕ) :
    incidentRaw ts x = incident (ts.map edgeSet) x := by
  unfold incidentRaw incident
  apply hitRaw_map
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, edgeSet, mem_insert,
    mem_singleton, or_assoc]

theorem selectedIdx_eq {es : Edges} (hd : es.Nodup) :
    (List.range es.length).map (selectedIdx es.length) = es.map (selected es) := by
  let f := fun i => es.getD i ∅
  have hf : (List.range es.length).map f = es := by
    refine List.ext_getElem (by simp) ?_
    intro i _ hi
    simp only [List.getElem_map, List.getElem_range, f, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
  calc
    _ = (List.range es.length).map (fun i => selected es (f i)) := by
      apply List.map_congr_left
      intro i hi
      have h := hitRaw_map (List.range es.length) f (fun r => i == r)
        (fun e => decide (f i = e)) (by
          intro r hr
          apply Bool.eq_iff_iff.mpr
          rw [beq_iff_eq, decide_eq_true_eq]
          exact (hd.getD_inj (List.mem_range.mp hi) (List.mem_range.mp hr)).symm)
      rw [hf] at h
      exact h
    _ = _ := by
      simpa only [List.map_map, Function.comp_def] using congrArg (List.map (selected es)) hf

def incArray (n : ℕ) (ts : List RawEdge) := (List.range n).map (incidentRaw ts)
def ecTable (m : ℕ) := atMostTable (2^m) 8 ((List.range m).map (selectedIdx m))
def vcTable (m : ℕ) (inc : List ℕ) := atMostTable (2^m) 10 inc

structure SubsetTables where
  full : ℕ
  edges : List ℕ
  vertices : List ℕ
  inc : Array ℕ

def makeTables (m : ℕ) (inc : List ℕ) : SubsetTables :=
  ⟨ones (2^m), ecTable m, vcTable m inc, inc.toArray⟩

def rawTables (n : ℕ) (ts : List RawEdge) := makeTables ts.length (incArray n ts)

def tableSlab (t : SubsetTables) (j k : ℕ) :=
  tableAt t.edges j &&& (t.full ^^^ tableAt t.edges (j-1)) &&& tableAt t.vertices k

def freeTestFast (t : SubsetTables) : Bool :=
  (List.range 8).all fun i => tableSlab t (i+1) (if i = 7 then 10 else i+2) == 0

def slabs (t : SubsetTables) : Array ℕ :=
  ((List.range 7).map fun i => tableSlab t (i+1) (i+1+2)).toArray

def pairMaskFast (inc cuts : Array ℕ) (x y : ℕ) :=
  let pmask := inc[x]?.getD 0 &&& inc[y]?.getD 0
  encode fun j => decide ((cuts[j-1]?.getD 0 &&& pmask) ≠ 0)

-- Reference tables connect all lookups to the original scalar theorems.
def refTables (n : ℕ) (es : Edges) :=
  makeTables es.length ((List.range n).map (incident es))

theorem rawTables_eq (n : ℕ) (ts : List RawEdge) :
    rawTables n ts = refTables n (ts.map edgeSet) := by
  simp only [rawTables, incArray, refTables, List.length_map,
    show incidentRaw ts = incident (ts.map edgeSet) from funext (incidentRaw_eq ts)]

theorem atMost_out {α : Type} {w i : ℕ} (hi : ¬ i < w)
    (v : α → ℕ) (l : List α) (j : ℕ) : (atMost w v l j).testBit i = false := by
  induction l generalizing j with
  | nil => simp [atMost_nil, ones, Nat.shiftLeft_eq, hi]
  | cons a l ih =>
    rw [atMost_cons]
    cases j <;> simp [ih]

theorem ec_bounded (es : Edges) (j : ℕ) : ones (width es) &&& ec es j = ec es j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < width es
  · rw [(ones_bit _ _).mpr hi, Bool.true_and]
  · rw [ec, atMost_out hi, Bool.and_false]

theorem tableSlab_eq {es : Edges} (hd : es.Nodup) (n j k : ℕ) (hj : j ≤ 8) (hk : k ≤ 10) :
    tableSlab (refTables n es) j k = slab n es j k := by
  simp only [tableSlab, refTables, makeTables, ecTable, vcTable, selectedIdx_eq hd,
    slab, ec_bounded]
  rw [atMostTable_at _ _ _ hj, atMostTable_at _ _ _ (show j-1 ≤ 8 by omega),
    atMostTable_at _ _ _ hk, ec, vc, width]

theorem freeTestFast_eq {es : Edges} (hd : es.Nodup) (n : ℕ) :
    freeTestFast (refTables n es) = freeTest n es := by
  apply Bool.eq_iff_iff.mpr
  rw [freeTestFast, freeTest, List.all_eq_true, List.all_eq_true]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have h := List.mem_range.mp hi
  rw [tableSlab_eq hd n (i+1) (if i = 7 then 10 else i+2) (by omega) (by split <;> omega)]

theorem ref_inc {n x : ℕ} (es : Edges) (hx : x < n) :
    (refTables n es).inc[x]?.getD 0 = incident es x := by
  simp only [refTables, makeTables, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range hx, Option.map_some, Option.getD_some]

theorem pairMaskFast_eq {n x y : ℕ} {es : Edges} (hd : es.Nodup) (hx : x < n) (hy : y < n) :
    pairMaskFast (refTables n es).inc (slabs (refTables n es)) x y =
      encode (pairTest n es x y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [pairMaskFast, encode, bit_pack, List.mem_range, Nat.add_sub_cancel,
    ref_inc es hx, ref_inc es hy]
  by_cases hi : i < 7
  · have he : (slabs (refTables n es))[i]?.getD 0 = slab n es (i+1) (i+1+2) := by
      simp only [slabs, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
      exact tableSlab_eq hd n (i+1) (i+1+2) (by omega) (by omega)
    rw [he, pairTest, Nat.and_assoc _ (incident es x) (incident es y)]
  · exact iff_of_false (fun h => hi h.1) (fun h => hi h.1)

end BESPi8
