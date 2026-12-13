module

public import BESPi8.Relabel

@[expose] public section

namespace BESPi8
open Finset

def pairs (c : ℕ) := (range (orderOfRow c)).powersetCard 2
def readMask (c : ℕ) := computed (orderOfRow c) (rowEdges c)

def rowOK (w : ℕ → ℕ) (c : ℕ) : Bool :=
  decide (rowEdges c).Nodup &&
  decide (verts (graphOf c) = range (orderOfRow c)) &&
  decide (∀ e ∈ graphOf c, e.card = 3) &&
  freeTest (orderOfRow c) (rowEdges c) &&
  decide (384 * (graphOf c).card ≤ ∑ p ∈ pairs c, w (readMask c p))

def SoundRow (w : ℕ → ℕ) (c : ℕ) :=
  Uniform (graphOf c) ∧ IsG8Free (graphOf c) ∧
    verts (graphOf c) = range (orderOfRow c) ∧
    (∀ p : Finset ℕ, p.card = 2 → readMask c p = mask (graphOf c) p) ∧
    LocalBound w 384 (graphOf c)

theorem row_sound {w : ℕ → ℕ} {c : ℕ} (h : rowOK w c = true) : SoundRow w c := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,hv⟩,hu⟩,ht⟩,hw⟩ := h
  have hf := free_sound hd hv ht
  have he : ∀ p : Finset ℕ, p.card = 2 → readMask c p = mask (graphOf c) p :=
    fun _ hp => computed_eq hd hv hu hf hp
  refine ⟨hu,hf,hv,he,?_⟩
  unfold LocalBound
  rw [hv]
  exact hw.trans_eq (sum_congr rfl (fun p hp => congrArg w (he p (mem_powersetCard.mp hp).2)))

-- Each counter occupies one byte. All rows have fewer than 256 unordered pairs.
def histogram (c : ℕ) := ∑ p ∈ pairs c, (1 : ℕ) <<< (8 * readMask c p)
def histCost (h : ℕ) := ∑ s ∈ range 128, ((h >>> (8 * s)) % 256) * W1 s

abbrev Anchor := ℕ × ℕ × ℕ × ℕ
def anchor (c s : ℕ) (p : Finset ℕ) : Anchor := (c,s,leftEnd p,rightEnd p)
def active (s : ℕ) : Bool :=
  s == 1 || s == 3 || s == 5 || s == 11 || s == 20 || s == 40 || s == 44

-- Individual triples are sorted. The catalogue keeps the order in which the
-- edges were generated, so use one bit per 15-bit triple to detect duplicates.
def rawEdges (c : ℕ) : List RawEdge :=
  (List.range (edgeCount c)).map fun i =>
    let t := c >>> (10+15*i)
    (t % 32, (t >>> 5) % 32, (t >>> 10) % 32)

theorem rawEdges_map (c : ℕ) : (rawEdges c).map edgeSet = rowEdges c := by
  simp only [rawEdges, rowEdges, List.map_map, Function.comp_def, edgeSet]

def edgeIndex (t : RawEdge) := t.1 + 32 * t.2.1 + 1024 * t.2.2

def checkEdges (n : ℕ) : List RawEdge → ℕ → Bool
  | [], _ => true
  | t :: ts, seen =>
    decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n) &&
      (seen.testBit (edgeIndex t) == false) &&
      checkEdges n ts (seen ||| (1 <<< edgeIndex t))

def vertexBits (f : ℕ → ℕ) : List RawEdge → ℕ
  | [] => 0
  | t :: ts =>
    ((1 <<< f t.1) ||| ((1 <<< f t.2.1) ||| (1 <<< f t.2.2))) ||| vertexBits f ts

def rawOK (n : ℕ) (ts : List RawEdge) :=
  checkEdges n ts 0 && (vertexBits id ts == ones n)

theorem ordered_edge_eq {n : ℕ} {t u : RawEdge}
    (ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n)
    (hu : u.1 < u.2.1 ∧ u.2.1 < u.2.2 ∧ u.2.2 < n)
    (he : edgeSet t = edgeSet u) : t = u := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨d,e,f⟩ := u
  change a < b ∧ b < c ∧ c < n at ht
  change d < e ∧ e < f ∧ f < n at hu
  change ({a,b,c} : Finset ℕ) = {d,e,f} at he
  have ha : a ∈ ({d,e,f} : Finset ℕ) := by rw [← he]; simp
  have hb : b ∈ ({d,e,f} : Finset ℕ) := by rw [← he]; simp
  have hc : c ∈ ({d,e,f} : Finset ℕ) := by rw [← he]; simp
  simp only [mem_insert, mem_singleton] at ha hb hc
  have h : a = d ∧ b = e ∧ c = f := by omega
  rw [h.1, h.2.1, h.2.2]

theorem checkEdges_sound {n seen : ℕ} {ts : List RawEdge} (h : checkEdges n ts seen = true) :
    (ts.map edgeSet).Nodup ∧ ∀ t ∈ ts,
      (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < n) ∧ seen.testBit (edgeIndex t) = false := by
  induction ts generalizing seen with
  | nil => simp
  | cons t ts ih =>
    simp only [checkEdges, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨ho,hb⟩,ht⟩ := h
    obtain ⟨hd,ha⟩ := ih ht
    rw [List.map_cons, List.nodup_cons]
    refine ⟨⟨?_,hd⟩,?_⟩
    · intro hm
      obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
      have heq := ordered_edge_eq (ha u hu).1 ho he
      subst u
      have hx := (ha t hu).2
      rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self,
        Bool.or_true] at hx
      contradiction
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨ho,hb⟩
      · obtain ⟨hu',hb'⟩ := ha u hu
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hb'
        exact ⟨hu',hb'.1⟩

theorem vertexBits_mem (f : ℕ → ℕ) (ts : List RawEdge) (i : ℕ) :
    (vertexBits f ts).testBit i = true ↔ i ∈ (verts (ts.map edgeSet).toFinset).image f := by
  induction ts with
  | nil => simp [vertexBits, verts]
  | cons t ts ih =>
    have hv : verts (insert (edgeSet t) (ts.map edgeSet).toFinset) =
        edgeSet t ∪ verts (ts.map edgeSet).toFinset := by
      simp only [verts, biUnion_insert, id_eq]
    rw [List.map_cons, List.toFinset_cons, hv, image_union, mem_union]
    simp only [vertexBits, Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq, edgeSet, image_insert,
      image_singleton, mem_insert, mem_singleton]
    grind

theorem row_vertexBits (c : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (vertexBits f (rawEdges c)).testBit i = true ↔ i ∈ (verts (graphOf c)).image f := by
  rw [vertexBits_mem, rawEdges_map, graphOf]

theorem rawOK_sound {c : ℕ} (h : rawOK (orderOfRow c) (rawEdges c) = true) :
    (rowEdges c).Nodup ∧ verts (graphOf c) = range (orderOfRow c) ∧
      Uniform (graphOf c) ∧ (graphOf c).card = edgeCount c := by
  rw [rawOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hd,ha⟩ := checkEdges_sound h.1
  rw [rawEdges_map] at hd
  refine ⟨hd,?_,?_,?_⟩
  · ext i
    have hi := row_vertexBits c id i
    rw [h.2, ones_bit, image_id] at hi
    exact hi.symm.trans mem_range.symm
  · intro e he
    rw [graphOf, ← rawEdges_map, List.mem_toFinset] at he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    obtain ⟨h₁,h₂,_⟩ := (ha t ht).1
    exact card_triple_eq_three_iff.mpr ⟨h₁.ne, (lt_trans h₁ h₂).ne, h₂.ne⟩
  · rw [graphOf, List.toFinset_card_of_nodup hd, rowEdges, List.length_map, List.length_range]

-- Orient each unordered pair once, with the larger endpoint as outer index.
theorem ordered_ends {x y : ℕ} (h : x < y) :
    leftEnd {x,y} = x ∧ rightEnd {x,y} = y := by
  have hr : rightEnd {x,y} = max x y := by
    exact (sup_insert (s := {y}) (b := x) (f := id)).trans
      (congrArg (fun v : ℕ => max x v) (sup_singleton (b := y) (f := id)))
  rw [max_eq_right h.le] at hr
  refine ⟨?_,hr⟩
  rw [leftEnd, hr, sum_insert (by simpa using h.ne), sum_singleton, Nat.add_sub_cancel]

theorem pair_coords {n : ℕ} {p : Finset ℕ} (hp : p ∈ (range n).powersetCard 2) :
    leftEnd p < rightEnd p ∧ rightEnd p < n := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [(ordered_ends h).1, (ordered_ends h).2]
    exact ⟨h,mem_range.mp (hs (by simp))⟩
  · rw [pair_comm x y, (ordered_ends h).1, (ordered_ends h).2]
    exact ⟨h,mem_range.mp (hs (by simp))⟩

theorem sum_pairs_ordered (n : ℕ) (f : Finset ℕ → ℕ) :
    (∑ y ∈ range n, ∑ x ∈ range y, f {x,y}) = ∑ p ∈ (range n).powersetCard 2, f p := by
  rw [sum_sigma' (σ := fun _ : ℕ => ℕ) (range n) (fun y => range y) (fun y x => f {x,y})]
  refine sum_bij' (fun a _ => {a.2,a.1}) (fun p _ => ⟨rightEnd p,leftEnd p⟩) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro a ha
    obtain ⟨hy,hx⟩ := mem_sigma.mp ha
    have hxy := mem_range.mp hx
    exact mem_powersetCard.mpr
      ⟨insert_subset (mem_range.mpr (hxy.trans (mem_range.mp hy))) (singleton_subset_iff.mpr hy),
        card_pair_eq_two_iff.mpr hxy.ne⟩
  · intro p hp
    obtain ⟨hxy,hy⟩ := pair_coords hp
    exact mem_sigma.mpr ⟨mem_range.mpr hy, mem_range.mpr hxy⟩
  · rintro ⟨y,x⟩ ha
    have he := ordered_ends (show x < y from mem_range.mp (mem_sigma.mp ha).2)
    change (⟨rightEnd {x,y},leftEnd {x,y}⟩ : Σ _ : ℕ, ℕ) = ⟨y,x⟩
    rw [he.1, he.2]
  · intro p hp
    exact (endpoints (mem_powersetCard.mp hp).2).symm

structure RowTotals where
  weight : ℕ
  hist : ℕ
  passed : Bool

def tally (f : ℕ → RowTotals) : ℕ → RowTotals
  | 0 => ⟨0,0,true⟩
  | i+1 =>
    let a := tally f i
    let b := f i
    ⟨a.weight + b.weight, a.hist + b.hist, a.passed && b.passed⟩

theorem tally_weight (f : ℕ → RowTotals) (n : ℕ) :
    (tally f n).weight = ∑ i ∈ range n, (f i).weight := by
  induction n with
  | zero => simp [tally]
  | succ n ih => simp only [tally, sum_range_succ, ih]

theorem tally_hist (f : ℕ → RowTotals) (n : ℕ) :
    (tally f n).hist = ∑ i ∈ range n, (f i).hist := by
  induction n with
  | zero => simp [tally]
  | succ n ih => simp only [tally, sum_range_succ, ih]

theorem tally_passed {f : ℕ → RowTotals} {n : ℕ} (h : (tally f n).passed = true)
    {i : ℕ} (hi : i < n) : (f i).passed = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [tally, Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

def scanPairs (n : ℕ) (t : SubsetTables) (w bump : ℕ → ℕ) (ok : ℕ → ℕ → ℕ → Bool) :=
  let cuts := slabs t
  tally (fun y => tally (fun x =>
    let s := pairMaskFast t.inc cuts x y
    ⟨w s, bump s, ok x y s⟩) y) n

theorem fast_read {c x y : ℕ} (hd : (rowEdges c).Nodup) (hxy : x < y)
    (hy : y < orderOfRow c) :
    let t := refTables (orderOfRow c) (rowEdges c)
    pairMaskFast t.inc (slabs t) x y = readMask c {x,y} := by
  dsimp only [readMask, computed]
  rw [(ordered_ends hxy).1, (ordered_ends hxy).2]
  exact pairMaskFast_eq hd (hxy.trans hy) hy

theorem fast_sum {c : ℕ} (hd : (rowEdges c).Nodup) (w : ℕ → ℕ) :
    let t := refTables (orderOfRow c) (rowEdges c)
    (∑ y ∈ range (orderOfRow c), ∑ x ∈ range y, w (pairMaskFast t.inc (slabs t) x y)) =
      ∑ p ∈ pairs c, w (readMask c p) := by
  dsimp only [pairs]
  rw [← sum_pairs_ordered]
  refine sum_congr rfl (fun y hy => sum_congr rfl (fun x hx => ?_))
  exact congrArg w (fast_read hd (mem_range.mp hx) (mem_range.mp hy))

-- Both checkers use the same traversal. In phase two the histogram increment
-- is zero and the per-pair predicate checks the identification instead.
def runRow (c : ℕ) (w bump : ℕ → ℕ) (ok : ℕ → ℕ → ℕ → Bool)
    (finish : ℕ → Bool) : Bool :=
  let n := orderOfRow c
  let ts := rawEdges c
  let t := rawTables n ts
  let r := scanPairs n t w bump ok
  rawOK n ts && freeTestFast t && decide (384 * edgeCount c ≤ r.weight) &&
    r.passed && finish r.hist

theorem runRow_sound {c : ℕ} {w bump : ℕ → ℕ} {ok : ℕ → ℕ → ℕ → Bool}
    {finish : ℕ → Bool} (h : runRow c w bump ok finish = true) :
    SoundRow w c ∧ (graphOf c).card = edgeCount c ∧
      (∀ p ∈ pairs c, ok (leftEnd p) (rightEnd p) (readMask c p) = true) ∧
      finish (∑ p ∈ pairs c, bump (readMask c p)) = true := by
  simp only [runRow, Bool.and_eq_true, decide_eq_true_eq, rawTables_eq, rawEdges_map] at h
  obtain ⟨⟨⟨⟨hr,hf⟩,hw⟩,hp⟩,hb⟩ := h
  obtain ⟨hd,hv,hu,hm⟩ := rawOK_sound hr
  rw [freeTestFast_eq hd] at hf
  simp only [scanPairs, tally_weight] at hw
  simp only [scanPairs, tally_hist] at hb
  rw [fast_sum hd w] at hw
  rw [fast_sum hd bump] at hb
  refine ⟨row_sound ?_,hm,?_,hb⟩
  · simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hd,hv⟩,hu⟩,hf⟩,by rw [hm]; exact hw⟩
  · intro p hmem
    obtain ⟨hxy,hy⟩ := pair_coords hmem
    unfold scanPairs at hp
    have hi := tally_passed (tally_passed hp hy) hxy
    let t := refTables (orderOfRow c) (rowEdges c)
    change ok (leftEnd p) (rightEnd p)
      (pairMaskFast t.inc (slabs t) (leftEnd p) (rightEnd p)) = true at hi
    have he : pairMaskFast t.inc (slabs t) (leftEnd p) (rightEnd p) = readMask c p := by
      have he' := fast_read hd hxy hy
      rw [← endpoints (mem_powersetCard.mp hmem).2] at he'
      exact he'
    rw [he] at hi
    exact hi

-- The histogram certificate has a second, independent weight check.
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumBelow f i + f i

theorem sumBelow_eq (f : ℕ → ℕ) (n : ℕ) : sumBelow f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => rw [sumBelow, sum_range_succ, ih]

def histCostFast (h : ℕ) := sumBelow (fun s => ((h >>> (8*s)) % 256) * W1 s) 128

theorem histCostFast_eq (h : ℕ) : histCostFast h = histCost h := sumBelow_eq _ _

def anchorCheck (roots : List Anchor) (c x y s : ℕ) : Bool :=
  if active s then
    (orderOfRow c == edgeCount c + 2) && roots.contains (c,s,x,y)
  else true

def baseOK (roots : List Anchor) (c h : ℕ) : Bool :=
  runRow c W1 (fun s => 1 <<< (8*s)) (anchorCheck roots c) fun z =>
    let n := orderOfRow c
    decide (n * (n-1) / 2 < 256) && (z == h) && decide (384 * edgeCount c ≤ histCostFast h)

def BaseResult (roots : List Anchor) (c : ℕ) :=
  SoundRow W1 c ∧ (pairs c).card < 256 ∧ 384 * (graphOf c).card ≤ histCost (histogram c) ∧
    ∀ p ∈ (verts (graphOf c)).powersetCard 2, active (mask (graphOf c) p) = true →
      (verts (graphOf c)).card = (graphOf c).card + 2 ∧ anchor c (mask (graphOf c) p) p ∈ roots

theorem base_sound {roots : List Anchor} {c h : ℕ} (ht : baseOK roots c h = true) :
    BaseResult roots c := by
  unfold baseOK at ht
  obtain ⟨hs,hm,ha,hz⟩ := runRow_sound ht
  change (decide (orderOfRow c * (orderOfRow c - 1) / 2 < 256) &&
    (histogram c == h) && decide (384 * edgeCount c ≤ histCostFast h)) = true at hz
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, histCostFast_eq] at hz
  obtain ⟨⟨hk,hh⟩,hw⟩ := hz
  refine ⟨hs,?_,?_,?_⟩
  · rw [pairs, card_powersetCard, card_range, Nat.choose_two_right]
    exact hk
  · rw [hm, hh]
    exact hw
  · intro p hp
    rw [← hs.2.2.2.1 p (mem_powersetCard.mp hp).2]
    intro hactive
    rw [hs.2.2.1] at hp
    have hroot := ha p hp
    simp only [anchorCheck, hactive, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      List.contains_iff_mem] at hroot
    rw [hs.2.2.1, card_range, hm]
    exact hroot

def collapse (p : Finset ℕ) (x : ℕ) := if x = rightEnd p then leftEnd p else x

-- Identifying y with x must leave exactly the other n-1 labels.
def collapseOK (n : ℕ) (ts : List RawEdge) (x y : ℕ) : Bool :=
  vertexBits (fun z => if z = y then x else z) ts == (ones n ^^^ (1 <<< y))

theorem collapseOK_card {c : ℕ} {p : Finset ℕ} (hp : p ∈ pairs c)
    (ht : collapseOK (orderOfRow c) (rawEdges c) (leftEnd p) (rightEnd p) = true) :
    (verts (relabel (collapse p) (graphOf c))).card < orderOfRow c := by
  have hy := (pair_coords hp).2
  have hb : vertexBits (collapse p) (rawEdges c) =
      ones (orderOfRow c) ^^^ (1 <<< rightEnd p) := eq_of_beq ht
  have he : verts (relabel (collapse p) (graphOf c)) =
      (range (orderOfRow c)).erase (rightEnd p) := by
    ext i
    rw [verts_label, ← row_vertexBits, hb, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul,
      mem_erase, mem_range]
    by_cases hi : i = rightEnd p
    · subst i
      rw [(ones_bit _ _).mpr hy, Nat.testBit_two_pow_self]
      simp
    · rw [Nat.testBit_two_pow_of_ne (Ne.symm hi)]
      simp [ones_bit, hi]
  rw [he]
  exact (card_erase_lt_of_mem (mem_range.mpr hy)).trans_eq (card_range _)

def secondOK (c : ℕ) : Bool :=
  let n := orderOfRow c
  let m := edgeCount c
  (n == m + 2) && (m == 6 || m == 7 || m == 9) &&
    runRow c W2 (fun _ => 0) (fun x y _ => collapseOK n (rawEdges c) x y) (fun _ => true)

def SecondResult (c : ℕ) :=
  SoundRow W2 c ∧ (verts (graphOf c)).card = (graphOf c).card + 2 ∧
    sizeOK (graphOf c).card ∧
    ∀ p ∈ (verts (graphOf c)).powersetCard 2,
      (relabel (collapse p) (graphOf c)).card = (graphOf c).card →
        ¬ IsG8Free (relabel (collapse p) (graphOf c))

theorem second_sound {c : ℕ} (ht : secondOK c = true) : SecondResult c := by
  simp only [secondOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨he,hm⟩,hr⟩ := ht
  obtain ⟨hs,hc,hp,_⟩ := runRow_sound hr
  have hsize : sizeOK (graphOf c).card := by
    rw [sizeOK, hc]
    exact or_assoc.mp hm
  refine ⟨hs,by rw [hs.2.2.1, card_range, he, hc],hsize,?_⟩
  intro p h heq hf
  rw [hs.2.2.1] at h
  have hl := size_floor hf (by rw [heq]; exact hsize)
  have hu := collapseOK_card h (hp p h)
  rw [heq, hc] at hl
  rw [he] at hu
  exact (not_lt.mpr hl) hu

theorem all_append {α : Type} {P : α → Prop} {xs ys : List α}
    (h : ∀ x ∈ xs, P x) (k : ∀ x ∈ ys, P x) : ∀ x ∈ xs ++ ys, P x :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

end BESPi8
