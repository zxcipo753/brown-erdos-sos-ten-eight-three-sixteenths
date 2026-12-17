module

public import BESPi8.BinTree

@[expose] public section

namespace BESPi8
open Finset

def subst5 (r x : ℕ) : ℕ := (r >>> (5 * x)) % 32

def sort3 (a b c : ℕ) : RawEdge :=
  let p1 := if a ≤ b then (a, b) else (b, a)
  let p2 := if p1.2 ≤ c then (p1.2, c) else (c, p1.2)
  let p3 := if p1.1 ≤ p2.1 then (p1.1, p2.1) else (p2.1, p1.1)
  (p3.1, p3.2, p2.2)

theorem edgeSet_sort3 (a b c : ℕ) : edgeSet (sort3 a b c) = {a, b, c} := by
  ext x
  simp only [sort3, edgeSet, mem_insert, mem_singleton]
  split_ifs <;> dsimp only <;> tauto

def mapRaw (f : ℕ → ℕ) (t : RawEdge) : RawEdge :=
  sort3 (f t.1) (f t.2.1) (f t.2.2)

theorem edgeSet_mapRaw (f : ℕ → ℕ) (t : RawEdge) :
    edgeSet (mapRaw f t) = (edgeSet t).image f := by
  rw [mapRaw, edgeSet_sort3]
  simp [edgeSet, image_insert, image_singleton]

def rawEdgeMem (u : RawEdge) (ds : List RawEdge) : Bool :=
  ds.any (fun v => u == v)

def mappedSub (f : ℕ → ℕ) (ts ds : List RawEdge) : Bool :=
  ts.all (fun t => rawEdgeMem (mapRaw f t) ds)

def mappedCovered (f : ℕ → ℕ) (ts ds : List RawEdge) : Bool :=
  ds.all (fun u => ts.any (fun t => mapRaw f t == u))

def relabelEq (f : ℕ → ℕ) (ts ds : List RawEdge) : Bool :=
  mappedSub f ts ds && mappedCovered f ts ds

def relabelUnionEq (fA : ℕ → ℕ) (tsA : List RawEdge) (fB : ℕ → ℕ) (tsB : List RawEdge)
    (ds : List RawEdge) : Bool :=
  mappedSub fA tsA ds && mappedSub fB tsB ds &&
    ds.all (fun u => tsA.any (fun t => mapRaw fA t == u) || tsB.any (fun t => mapRaw fB t == u))

theorem relabel_sub_of_mappedSub {f : ℕ → ℕ} {c d : ℕ}
    (h : mappedSub f (rawEdges c) (rawEdges d) = true) :
    relabel f (graphOf c) ⊆ graphOf d := by
  intro e he
  rw [relabel, graphOf, ← rawEdges_map, mem_image] at he
  obtain ⟨e0, he0, rfl⟩ := he
  rw [List.mem_toFinset, List.mem_map] at he0
  obtain ⟨t, ht, rfl⟩ := he0
  have hm := List.all_eq_true.mp h t ht
  rw [rawEdgeMem, List.any_eq_true] at hm
  obtain ⟨u, hu, heq⟩ := hm
  rw [beq_iff_eq] at heq
  rw [← edgeSet_mapRaw, heq, graphOf, ← rawEdges_map, List.mem_toFinset]
  exact List.mem_map.mpr ⟨u, hu, rfl⟩

theorem relabelEq_sound {f : ℕ → ℕ} {c d : ℕ}
    (h : relabelEq f (rawEdges c) (rawEdges d) = true) :
    relabel f (graphOf c) = graphOf d := by
  rw [relabelEq, Bool.and_eq_true] at h
  apply Subset.antisymm (relabel_sub_of_mappedSub h.1)
  intro e he
  rw [graphOf, ← rawEdges_map, List.mem_toFinset, List.mem_map] at he
  obtain ⟨u, hu, rfl⟩ := he
  have hm := List.all_eq_true.mp h.2 u hu
  rw [List.any_eq_true] at hm
  obtain ⟨t, ht, heq⟩ := hm
  rw [beq_iff_eq] at heq
  rw [← heq, edgeSet_mapRaw, relabel, graphOf, ← rawEdges_map]
  exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))

theorem relabelUnionEq_sound {fA fB : ℕ → ℕ} {cA cB d : ℕ}
    (h : relabelUnionEq fA (rawEdges cA) fB (rawEdges cB) (rawEdges d) = true) :
    relabel fA (graphOf cA) ∪ relabel fB (graphOf cB) = graphOf d := by
  rw [relabelUnionEq, Bool.and_eq_true, Bool.and_eq_true] at h
  apply Subset.antisymm (union_subset (relabel_sub_of_mappedSub h.1.1) (relabel_sub_of_mappedSub h.1.2))
  intro e he
  rw [graphOf, ← rawEdges_map, List.mem_toFinset, List.mem_map] at he
  obtain ⟨u, hu, rfl⟩ := he
  have hm := List.all_eq_true.mp h.2 u hu
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hm
  rcases hm with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
  · rw [beq_iff_eq] at heq
    rw [← heq, edgeSet_mapRaw]
    exact mem_union_left _ (mem_image_of_mem _
      (by rw [graphOf, ← rawEdges_map, List.mem_toFinset]; exact List.mem_map.mpr ⟨t, ht, rfl⟩))
  · rw [beq_iff_eq] at heq
    rw [← heq, edgeSet_mapRaw]
    exact mem_union_right _ (mem_image_of_mem _
      (by rw [graphOf, ← rawEdges_map, List.mem_toFinset]; exact List.mem_map.mpr ⟨t, ht, rfl⟩))

-- Edge-subset witness evaluation and popcount.
def popBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, vb => popBits k vb + (if vb.testBit k then 1 else 0)

theorem popBits_eq_card (k vb : ℕ) :
    popBits k vb = ((range k).filter (fun v => vb.testBit v = true)).card := by
  induction k with
  | zero => simp [popBits]
  | succ k ih =>
    rw [popBits, ih, range_add_one, filter_insert]
    have hnot : k ∉ (range k).filter (fun v => vb.testBit v = true) := by
      simp
    by_cases hb : vb.testBit k = true
    · simp [hb, card_insert_of_notMem hnot]
    · simp [hb]

def edgeOfCode (c i : ℕ) : Finset ℕ :=
  let t := c >>> (10 + 15 * i)
  {t % 32, (t >>> 5) % 32, (t >>> 10) % 32}

def evalMaskAux (c w : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 =>
    let r := evalMaskAux c w i
    if w.testBit i then
      let t := c >>> (10 + 15 * i)
      let a := t % 32
      let b := (t >>> 5) % 32
      let d := (t >>> 10) % 32
      (r.1 + 1, r.2 ||| (1 <<< a) ||| (1 <<< b) ||| (1 <<< d))
    else r

def subsetOfMask (c w k : ℕ) : Graph ℕ :=
  ((range k).filter (fun i => w.testBit i = true)).image (edgeOfCode c)

theorem rowEdges_eq_map_edgeOfCode (c : ℕ) :
    rowEdges c = (List.range (edgeCount c)).map (edgeOfCode c) := rfl

theorem edgeOfCode_injOn {c : ℕ} (hd : (rowEdges c).Nodup) :
    Set.InjOn (edgeOfCode c) (range (edgeCount c) : Set ℕ) := by
  intro i hi j hj heq
  rw [mem_coe, mem_range] at hi hj
  rw [rowEdges_eq_map_edgeOfCode, List.nodup_map_iff_inj_on List.nodup_range] at hd
  exact hd i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) heq

theorem subsetOfMask_sub {c w k : ℕ} (hk : k ≤ edgeCount c) :
    subsetOfMask c w k ⊆ graphOf c := by
  intro e he
  rw [subsetOfMask, mem_image] at he
  obtain ⟨i, hi, rfl⟩ := he
  have hilt : i < edgeCount c := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi).1) hk
  rw [graphOf, rowEdges_eq_map_edgeOfCode, List.mem_toFinset]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hilt, rfl⟩

theorem evalMaskAux_fst_eq_card {c w k : ℕ} (hd : (rowEdges c).Nodup) (hk : k ≤ edgeCount c) :
    (evalMaskAux c w k).1 = (subsetOfMask c w k).card := by
  have hsub : (range k).filter (fun i => w.testBit i = true) ⊆ range (edgeCount c) :=
    Subset.trans (filter_subset _ _) (range_mono hk)
  rw [subsetOfMask, card_image_of_injOn ((edgeOfCode_injOn hd).mono (by exact_mod_cast hsub))]
  clear hsub hk hd
  induction k with
  | zero => simp [evalMaskAux]
  | succ k ih =>
    rw [evalMaskAux, range_add_one, filter_insert]
    have hnot : k ∉ (range k).filter (fun i => w.testBit i = true) := by simp
    by_cases hb : w.testBit k = true
    · simp [hb, ih, card_insert_of_notMem hnot]
    · simp [hb, ih]

theorem evalMaskAux_snd_bit (c w k v : ℕ) :
    (evalMaskAux c w k).2.testBit v = true ↔ v ∈ verts (subsetOfMask c w k) := by
  induction k with
  | zero => simp [evalMaskAux, subsetOfMask, verts]
  | succ k ih =>
    rw [evalMaskAux, subsetOfMask, range_add_one, filter_insert]
    by_cases hb : w.testBit k = true
    · simp only [hb, ↓reduceIte, image_insert, verts, biUnion_insert, id_eq, mem_union]
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
      simp only [Bool.or_eq_true, ih, subsetOfMask, verts, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq, edgeOfCode, mem_insert, mem_singleton]
      grind
    · simp [hb, ih, subsetOfMask]

theorem evalMaskAux_verts_card {c w k : ℕ}
    (hv : verts (graphOf c) = range (orderOfRow c)) (hk : k ≤ edgeCount c) :
    (verts (subsetOfMask c w k)).card = popBits (orderOfRow c) (evalMaskAux c w k).2 := by
  rw [popBits_eq_card]
  apply congrArg Finset.card
  ext v
  rw [mem_filter, mem_range, evalMaskAux_snd_bit]
  constructor
  · intro hvS
    have hvG : v ∈ verts (graphOf c) := verts_mono (subsetOfMask_sub hk) hvS
    rw [hv, mem_range] at hvG
    exact ⟨hvG, hvS⟩
  · exact And.right

def witnessClaimOK (c x y j w : ℕ) : Bool :=
  let r := evalMaskAux c w (edgeCount c)
  (r.1 == j) && r.2.testBit x && r.2.testBit y &&
    decide (popBits (orderOfRow c) r.2 ≤ j + 2)

theorem witnessClaimOK_sound {c x y j w : ℕ}
    (hraw : rawOK (orderOfRow c) (rawEdges c) = true)
    (h : witnessClaimOK c x y j w = true) :
    Claim (graphOf c) {x, y} j := by
  obtain ⟨hd, hv, _, _⟩ := rawOK_sound hraw
  simp only [witnessClaimOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hec, hbx⟩, hby⟩, hpop⟩ := h
  refine ⟨subsetOfMask c w (edgeCount c), subsetOfMask_sub le_rfl, ?_, ?_⟩
  · rw [← evalMaskAux_fst_eq_card hd le_rfl, hec]
  · have hx : x ∈ verts (subsetOfMask c w (edgeCount c)) := (evalMaskAux_snd_bit _ _ _ _).mp hbx
    have hy : y ∈ verts (subsetOfMask c w (edgeCount c)) := (evalMaskAux_snd_bit _ _ _ _).mp hby
    have hun : {x, y} ∪ verts (subsetOfMask c w (edgeCount c)) =
        verts (subsetOfMask c w (edgeCount c)) :=
      union_eq_right.mpr (insert_subset hx (singleton_subset_iff.mpr hy))
    rw [hun, evalMaskAux_verts_card hv le_rfl]
    exact hpop

def witnessKillOK (c x y w : ℕ) : Bool :=
  let r := evalMaskAux c w (edgeCount c)
  let pc := popBits (orderOfRow c) r.2
  r.2.testBit x && r.2.testBit y &&
    ((decide (1 ≤ r.1 ∧ r.1 ≤ 7) && decide (pc ≤ r.1 + 2)) ||
     ((r.1 == 8) && decide (pc ≤ 11)))

theorem witnessKillOK_sound {c x y w : ℕ}
    (hraw : rawOK (orderOfRow c) (rawEdges c) = true)
    (h : witnessKillOK c x y w = true) :
    (∃ j, 1 ≤ j ∧ j ≤ 7 ∧ Claim (graphOf c) {x, y} j) ∨
    (∃ S ⊆ graphOf c, S.card = 8 ∧ x ∈ verts S ∧ y ∈ verts S ∧ (verts S).card ≤ 11) := by
  obtain ⟨hd, hv, _, _⟩ := rawOK_sound hraw
  simp only [witnessKillOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hbx, hby⟩, hcase⟩ := h
  have hx : x ∈ verts (subsetOfMask c w (edgeCount c)) := (evalMaskAux_snd_bit _ _ _ _).mp hbx
  have hy : y ∈ verts (subsetOfMask c w (edgeCount c)) := (evalMaskAux_snd_bit _ _ _ _).mp hby
  have hun : {x, y} ∪ verts (subsetOfMask c w (edgeCount c)) =
      verts (subsetOfMask c w (edgeCount c)) :=
    union_eq_right.mpr (insert_subset hx (singleton_subset_iff.mpr hy))
  have hvc := evalMaskAux_verts_card (w := w) hv le_rfl
  have hec := evalMaskAux_fst_eq_card (w := w) hd le_rfl
  rcases hcase with ⟨⟨h1, h7⟩, hpc⟩ | ⟨h8, hpc⟩
  · left
    refine ⟨(evalMaskAux c w (edgeCount c)).1, h1, h7,
      subsetOfMask c w (edgeCount c), subsetOfMask_sub le_rfl, hec.symm, ?_⟩
    rw [hun, hvc]
    exact hpc
  · right
    refine ⟨subsetOfMask c w (edgeCount c), subsetOfMask_sub le_rfl, hec.symm.trans h8,
      hx, hy, ?_⟩
    rw [hvc]
    exact hpc

-- Fast O(m^2) computation of all pairs with low mask (1-claim or 2-claim).
def pairBit (x y : ℕ) : ℕ :=
  if x < y then 1 <<< (32 * y + x) else 1 <<< (32 * x + y)

theorem pairBit_test {x y : ℕ} (hxy : x < y) :
    (pairBit x y).testBit (32 * y + x) = true ∧ (pairBit y x).testBit (32 * y + x) = true := by
  have hny : ¬ y < x := Nat.not_lt.mpr hxy.le
  simp [pairBit, hxy, hny, Nat.shiftLeft_eq]

def edgePairsBits (t : RawEdge) : ℕ :=
  pairBit t.1 t.2.1 ||| pairBit t.1 t.2.2 ||| pairBit t.2.1 t.2.2

def sharedPairBit (t u : RawEdge) : ℕ :=
  let t1 := t.1; let t2 := t.2.1; let t3 := t.2.2
  let u1 := u.1; let u2 := u.2.1; let u3 := u.2.2
  let inU (z : ℕ) : Bool := z == u1 || z == u2 || z == u3
  let inT (z : ℕ) : Bool := z == t1 || z == t2 || z == t3
  let cnt := (if inU t1 then 1 else 0) + (if inU t2 then 1 else 0) + (if inU t3 then 1 else 0)
  if cnt == 2 then
    let x := if !inU t1 then t1 else if !inU t2 then t2 else t3
    let y := if !inT u1 then u1 else if !inT u2 then u2 else u3
    pairBit x y
  else 0

def lowMaskFold (t : RawEdge) : List RawEdge → ℕ → ℕ
  | [], acc => acc
  | u :: us, acc => lowMaskFold t us (acc ||| sharedPairBit t u)

def lowMaskAux : List RawEdge → ℕ
  | [] => 0
  | t :: ts => edgePairsBits t ||| lowMaskFold t ts (lowMaskAux ts)

def lowMask (c : ℕ) : ℕ := lowMaskAux (rawEdges c)

theorem lowMaskFold_mono (t : RawEdge) (us : List RawEdge) (acc k : ℕ)
    (h : acc.testBit k = true) : (lowMaskFold t us acc).testBit k = true := by
  induction us generalizing acc with
  | nil => exact h
  | cons u us ih =>
    apply ih
    rw [Nat.testBit_or, h, Bool.true_or]

theorem lowMaskFold_mem (t : RawEdge) {us : List RawEdge} {u : RawEdge} (hu : u ∈ us)
    (acc k : ℕ) (h : (sharedPairBit t u).testBit k = true) :
    (lowMaskFold t us acc).testBit k = true := by
  induction us generalizing acc with
  | nil => contradiction
  | cons v vs ih =>
    rcases List.mem_cons.mp hu with rfl | hv
    · rw [lowMaskFold]
      apply lowMaskFold_mono
      rw [Nat.testBit_or, h, Bool.or_true]
    · rw [lowMaskFold]
      exact ih hv _

theorem lowMaskAux_edge {ts : List RawEdge} {t : RawEdge} (ht : t ∈ ts) (k : ℕ)
    (h : (edgePairsBits t).testBit k = true) : (lowMaskAux ts).testBit k = true := by
  induction ts with
  | nil => contradiction
  | cons a l ih =>
    rw [lowMaskAux, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ht with rfl | hl
    · exact Or.inl h
    · exact Or.inr (lowMaskFold_mono a l _ k (ih hl))

theorem lowMaskAux_pair {ts : List RawEdge} {t u : RawEdge}
    (ht : t ∈ ts) (hu : u ∈ ts) (hne : t ≠ u) (k : ℕ)
    (h1 : (sharedPairBit t u).testBit k = true)
    (h2 : (sharedPairBit u t).testBit k = true) :
    (lowMaskAux ts).testBit k = true := by
  induction ts with
  | nil => contradiction
  | cons a l ih =>
    rw [lowMaskAux, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ht with rfl | ht' <;> rcases List.mem_cons.mp hu with rfl | hu'
    · exact (hne rfl).elim
    · exact Or.inr (lowMaskFold_mem t hu' _ k h1)
    · exact Or.inr (lowMaskFold_mem u ht' _ k h2)
    · exact Or.inr (lowMaskFold_mono a l _ k (ih ht' hu'))

theorem edgePairsBits_complete {t : RawEdge} {x y : ℕ}
    (ho : t.1 < t.2.1 ∧ t.2.1 < t.2.2) (hxy : x < y)
    (hx : x ∈ edgeSet t) (hy : y ∈ edgeSet t) :
    (edgePairsBits t).testBit (32 * y + x) = true := by
  obtain ⟨a, b, d⟩ := t
  dsimp only at ho
  simp only [edgeSet, mem_insert, mem_singleton] at hx hy
  simp only [edgePairsBits, Nat.testBit_or, Bool.or_eq_true]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    try (exfalso; omega)
  · exact Or.inl (Or.inl (pairBit_test hxy).1)
  · exact Or.inl (Or.inr (pairBit_test hxy).1)
  · exact Or.inr (pairBit_test hxy).1

private theorem card_filter_triple {a b c : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (({a, b, c} : Finset ℕ).filter p).card =
      (if p a then 1 else 0) + (if p b then 1 else 0) + (if p c then 1 else 0) := by
  rw [card_filter, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
  omega

theorem sharedPairBit_complete {t u : RawEdge} {x y : ℕ}
    (hot : t.1 < t.2.1 ∧ t.2.1 < t.2.2) (hou : u.1 < u.2.1 ∧ u.2.1 < u.2.2)
    (hxy : x < y) (hcard : (edgeSet t ∪ edgeSet u).card = 4)
    (hsub : {x, y} ⊆ edgeSet t ∪ edgeSet u)
    (hnt : ¬ ({x, y} ⊆ edgeSet t)) (hnu : ¬ ({x, y} ⊆ edgeSet u)) :
    (sharedPairBit t u).testBit (32 * y + x) = true := by
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨u1, u2, u3⟩ := u
  dsimp only at hot hou
  have ht_ne : t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 := ⟨hot.1.ne, (lt_trans hot.1 hot.2).ne, hot.2.ne⟩
  have hu_ne : u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 := ⟨hou.1.ne, (lt_trans hou.1 hou.2).ne, hou.2.ne⟩
  have hct : (edgeSet (t1, t2, t3)).card = 3 :=
    card_triple_eq_three_iff.mpr ht_ne
  have hcu : (edgeSet (u1, u2, u3)).card = 3 :=
    card_triple_eq_three_iff.mpr hu_ne
  have hinter : (edgeSet (t1, t2, t3) ∩ edgeSet (u1, u2, u3)).card = 2 := by
    have h := card_union_add_card_inter (edgeSet (t1, t2, t3)) (edgeSet (u1, u2, u3))
    omega
  have hmemU (z : ℕ) : (z == u1 || z == u2 || z == u3) = true ↔ z ∈ edgeSet (u1, u2, u3) := by
    simp [edgeSet, Bool.or_eq_true, beq_iff_eq, or_assoc]
  have hmemT (z : ℕ) : (z == t1 || z == t2 || z == t3) = true ↔ z ∈ edgeSet (t1, t2, t3) := by
    simp [edgeSet, Bool.or_eq_true, beq_iff_eq, or_assoc]
  have hxU : x ∈ edgeSet (t1, t2, t3) ∪ edgeSet (u1, u2, u3) := hsub (by simp)
  have hyU : y ∈ edgeSet (t1, t2, t3) ∪ edgeSet (u1, u2, u3) := hsub (by simp)
  have hcnt :
      (if (t1 == u1 || t1 == u2 || t1 == u3) then 1 else 0) +
      (if (t2 == u1 || t2 == u2 || t2 == u3) then 1 else 0) +
      (if (t3 == u1 || t3 == u2 || t3 == u3) then 1 else 0) = 2 := by
    have hfilt : edgeSet (t1, t2, t3) ∩ edgeSet (u1, u2, u3) =
        ({t1, t2, t3} : Finset ℕ).filter (fun z => z ∈ edgeSet (u1, u2, u3)) := by
      ext z; simp [edgeSet]
    rw [hfilt, card_filter_triple _ ht_ne.1 ht_ne.2.1 ht_ne.2.2] at hinter
    simp only [hmemU]
    exact hinter
  have hcntT :
      (if u1 ∈ edgeSet (t1, t2, t3) then 1 else 0) +
      (if u2 ∈ edgeSet (t1, t2, t3) then 1 else 0) +
      (if u3 ∈ edgeSet (t1, t2, t3) then 1 else 0) = 2 := by
    have hfilt : edgeSet (u1, u2, u3) ∩ edgeSet (t1, t2, t3) =
        ({u1, u2, u3} : Finset ℕ).filter (fun z => z ∈ edgeSet (t1, t2, t3)) := by
      ext z; simp [edgeSet]
    rw [inter_comm, hfilt, card_filter_triple _ hu_ne.1 hu_ne.2.1 hu_ne.2.2] at hinter
    exact hinter
  -- Identify the unique element a ∈ edgeSet t \ edgeSet u and b ∈ edgeSet u \ edgeSet t.
  unfold sharedPairBit
  dsimp only
  rw [show ((if (t1 == u1 || t1 == u2 || t1 == u3) = true then 1 else 0) +
      (if (t2 == u1 || t2 == u2 || t2 == u3) = true then 1 else 0) +
      (if (t3 == u1 || t3 == u2 || t3 == u3) = true then 1 else 0) == 2) = true from
      beq_iff_eq.mpr hcnt]
  simp only [↓reduceIte]
  set a := if !(t1 == u1 || t1 == u2 || t1 == u3) then t1
           else if !(t2 == u1 || t2 == u2 || t2 == u3) then t2 else t3
  set b := if !(u1 == t1 || u1 == t2 || u1 == t3) then u1
           else if !(u2 == t1 || u2 == t2 || u2 == t3) then u2 else u3
  have ha : ∀ z ∈ edgeSet (t1, t2, t3), z ∉ edgeSet (u1, u2, u3) → z = a := by
    intro z hzt hzu
    simp only [edgeSet, mem_insert, mem_singleton] at hzt
    simp only [a, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hmemU]
    simp only [hmemU] at hcnt
    split_ifs at hcnt ⊢ <;> grind
  have hb : ∀ z ∈ edgeSet (u1, u2, u3), z ∉ edgeSet (t1, t2, t3) → z = b := by
    intro z hzu hzt
    simp only [edgeSet, mem_insert, mem_singleton] at hzu
    simp only [b, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hmemT]
    split_ifs at hcntT ⊢ <;> grind
  have hab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    rw [mem_union] at hxU hyU
    by_cases hxt : x ∈ edgeSet (t1, t2, t3) <;>
    by_cases hxu : x ∈ edgeSet (u1, u2, u3) <;>
    by_cases hyt : y ∈ edgeSet (t1, t2, t3) <;>
    by_cases hyu : y ∈ edgeSet (u1, u2, u3)
    · exact (hnt (insert_subset hxt (singleton_subset_iff.mpr hyt))).elim
    · exact (hnt (insert_subset hxt (singleton_subset_iff.mpr hyt))).elim
    · exact (hnu (insert_subset hxu (singleton_subset_iff.mpr hyu))).elim
    · exact (hyU.elim hyt hyu).elim
    · exact (hnt (insert_subset hxt (singleton_subset_iff.mpr hyt))).elim
    · exact (hnt (insert_subset hxt (singleton_subset_iff.mpr hyt))).elim
    · exact Or.inl ⟨ha x hxt hxu, hb y (hyU.resolve_left hyt) hyt⟩
    · exact (hyU.elim hyt hyu).elim
    · exact (hnu (insert_subset hxu (singleton_subset_iff.mpr hyu))).elim
    · exact Or.inr ⟨hb x hxu hxt, ha y hyt hyu⟩
    · exact (hnu (insert_subset hxu (singleton_subset_iff.mpr hyu))).elim
    · exact (hyU.elim hyt hyu).elim
    · exact (hxU.elim hxt hxu).elim
    · exact (hxU.elim hxt hxu).elim
    · exact (hxU.elim hxt hxu).elim
    · exact (hxU.elim hxt hxu).elim
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (pairBit_test hxy).1
  · exact (pairBit_test hxy).2

theorem lowMask_complete {c x y : ℕ} (hraw : rawOK (orderOfRow c) (rawEdges c) = true)
    (hxy : x < y) (hlow : low (mask (graphOf c) {x, y}) = true) :
    (lowMask c).testBit (32 * y + x) = true := by
  have hchk := (Bool.and_eq_true_iff.mp hraw).1
  obtain ⟨_, hall⟩ := checkEdges_sound hchk
  obtain ⟨_, _, hu, _⟩ := rawOK_sound hraw
  rcases (low_iff _ _).mp hlow with ⟨S, hS, hcard1, hv1⟩ | ⟨S, hS, hcard2, hv2⟩
  · obtain ⟨e, rfl⟩ := card_eq_one.mp hcard1
    have heG : e ∈ graphOf c := hS (mem_singleton_self _)
    have hce : e.card = 3 := hu e heG
    rw [verts_single] at hv1
    have hsub : {x, y} ⊆ e := by
      have heq := eq_of_subset_of_card_le (subset_union_right (s₁ := {x, y}) (s₂ := e)) (hv1.trans_eq hce.symm)
      rw [heq]
      exact subset_union_left
    rw [graphOf, ← rawEdges_map, List.mem_toFinset, List.mem_map] at heG
    obtain ⟨t, ht, rfl⟩ := heG
    obtain ⟨h1, h2, _⟩ := (hall t ht).1
    exact lowMaskAux_edge ht _ (edgePairsBits_complete ⟨h1, h2⟩ hxy (hsub (by simp)) (hsub (by simp)))
  · obtain ⟨e1, e2, hne, rfl⟩ := card_eq_two.mp hcard2
    have he1 : e1 ∈ graphOf c := hS (by simp)
    have he2 : e2 ∈ graphOf c := hS (by simp)
    have hce1 : e1.card = 3 := hu e1 he1
    have hce2 : e2.card = 3 := hu e2 he2
    have hvs : verts ({e1, e2} : Graph ℕ) = e1 ∪ e2 := by simp [verts]
    rw [hvs] at hv2
    have hun_ge : 4 ≤ (e1 ∪ e2).card := by
      by_contra hlt
      have hle : (e1 ∪ e2).card ≤ 3 := by omega
      have h1 : e1 = e1 ∪ e2 := eq_of_subset_of_card_le subset_union_left (hle.trans_eq hce1.symm)
      have h2 : e2 = e1 ∪ e2 := eq_of_subset_of_card_le subset_union_right (hle.trans_eq hce2.symm)
      exact hne (h1.trans h2.symm)
    have hun_eq : (e1 ∪ e2).card = 4 := by
      have := card_le_card (subset_union_right (s₁ := {x, y}) (s₂ := e1 ∪ e2))
      omega
    have hsub : {x, y} ⊆ e1 ∪ e2 := by
      have heq := eq_of_subset_of_card_le (subset_union_right (s₁ := {x, y}) (s₂ := e1 ∪ e2)) (hv2.trans_eq hun_eq.symm)
      rw [heq]
      exact subset_union_left
    rw [graphOf, ← rawEdges_map, List.mem_toFinset, List.mem_map] at he1 he2
    obtain ⟨t, ht, rfl⟩ := he1
    obtain ⟨u, hu', rfl⟩ := he2
    obtain ⟨ht1, ht2, _⟩ := (hall t ht).1
    obtain ⟨hu1, hu2, _⟩ := (hall u hu').1
    by_cases hst : {x, y} ⊆ edgeSet t
    · exact lowMaskAux_edge ht _ (edgePairsBits_complete ⟨ht1, ht2⟩ hxy (hst (by simp)) (hst (by simp)))
    by_cases hsu : {x, y} ⊆ edgeSet u
    · exact lowMaskAux_edge hu' _ (edgePairsBits_complete ⟨hu1, hu2⟩ hxy (hsu (by simp)) (hsu (by simp)))
    have htu : t ≠ u := fun heq => hne (congrArg edgeSet heq)
    exact lowMaskAux_pair ht hu' htu _
      (sharedPairBit_complete ⟨ht1, ht2⟩ ⟨hu1, hu2⟩ hxy hun_eq hsub hst hsu)
      (sharedPairBit_complete ⟨hu1, hu2⟩ ⟨ht1, ht2⟩ hxy (by rw [union_comm]; exact hun_eq)
        (by rw [union_comm]; exact hsub) hsu hst)

-- Algebraic cardinality-forcing helpers for internal gluing, automorphisms, and external gluing.
theorem aut_injOn_of_relabelEq {c : ℕ} {aut : ℕ → ℕ}
    (_hv : verts (graphOf c) = range (orderOfRow c))
    (hrel : relabel aut (graphOf c) = graphOf c) :
    Set.InjOn aut (verts (graphOf c)) := by
  apply card_image_iff.mp
  rw [← verts_label, hrel]

theorem internal_factor_exists {V : Type} [DecidableEq V] {c d x y : ℕ} {p : ℕ → ℕ} {φ : ℕ → V}
    (hvc : verts (graphOf c) = range (orderOfRow c))
    (hvd : verts (graphOf d) = range (orderOfRow d))
    (hord : orderOfRow d = orderOfRow c - 1)
    (hxy : x < y) (hy : y < orderOfRow c)
    (hpxy : p x = p y) (hrel : relabel p (graphOf c) = graphOf d)
    (hφxy : φ x = φ y) :
    ∃ φ' : ℕ → V, ∀ z < orderOfRow c, φ' (p z) = φ z := by
  classical
  let S := (range (orderOfRow c)).erase y
  have hxS : x ∈ S := mem_erase.mpr ⟨hxy.ne, mem_range.mpr (hxy.trans hy)⟩
  have hSimg : S.image p = range (orderOfRow d) := by
    rw [← hvd, ← hrel, verts_label, hvc]
    ext w
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_range.mp (mem_of_mem_erase hz), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      by_cases hzy : z = y
      · subst z
        exact ⟨x, hxS, hpxy⟩
      · exact ⟨z, mem_erase.mpr ⟨hzy, mem_range.mpr hz⟩, rfl⟩
  have hScard : S.card = orderOfRow d := by
    rw [card_erase_of_mem (mem_range.mpr hy), card_range, hord]
  have hinj : Set.InjOn p S := by
    apply card_image_iff.mp
    rw [hSimg, card_range, hScard]
  let φ' : ℕ → V := fun w =>
    if h : ∃ z ∈ S, p z = w then φ (Classical.choose h) else φ x
  refine ⟨φ', fun z hz => ?_⟩
  let z' := if z = y then x else z
  have hz'S : z' ∈ S := by
    by_cases hzy : z = y
    · simp [z', hzy, hxS]
    · simp only [z', hzy, ↓reduceIte]
      exact mem_erase.mpr ⟨hzy, mem_range.mpr hz⟩
  have hpz' : p z' = p z := by
    by_cases hzy : z = y
    · simp [z', hzy, hpxy]
    · simp [z', hzy]
  have hφz' : φ z' = φ z := by
    by_cases hzy : z = y
    · simp [z', hzy, hφxy]
    · simp [z', hzy]
  have hex : ∃ u ∈ S, p u = p z := ⟨z', hz'S, hpz'⟩
  simp only [φ', hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = z' := hinj hspec.1 hz'S (hspec.2.trans hpz'.symm)
  rw [heq, hφz']

theorem ext_gluing_structure {cA cB d uA vA uB vB : ℕ} {fA fB : ℕ → ℕ}
    (hvA : verts (graphOf cA) = range (orderOfRow cA))
    (hvB : verts (graphOf cB) = range (orderOfRow cB))
    (hvD : verts (graphOf d) = range (orderOfRow d))
    (hmA : (graphOf cA).card = edgeCount cA)
    (hmB : (graphOf cB).card = edgeCount cB)
    (hmD : (graphOf d).card = edgeCount d)
    (hord : orderOfRow d = orderOfRow cA + orderOfRow cB - 2)
    (hcnt : edgeCount d = edgeCount cA + edgeCount cB)
    (huA : uA < orderOfRow cA) (hvA' : vA < orderOfRow cA)
    (huB : uB < orderOfRow cB) (hvB' : vB < orderOfRow cB)
    (heq1 : fA uA = fB uB) (heq2 : fA vA = fB vB) (hne : fA uA ≠ fA vA)
    (hrel : relabel fA (graphOf cA) ∪ relabel fB (graphOf cB) = graphOf d) :
    Set.InjOn fA (verts (graphOf cA)) ∧
    Set.InjOn fB (verts (graphOf cB)) ∧
    verts (relabel fA (graphOf cA)) ∩ verts (relabel fB (graphOf cB)) = {fA uA, fA vA} ∧
    Disjoint (relabel fA (graphOf cA)) (relabel fB (graphOf cB)) := by
  let VA := (verts (graphOf cA)).image fA
  let VB := (verts (graphOf cB)).image fB
  have hun : VA ∪ VB = range (orderOfRow d) := by
    rw [← hvD, ← hrel, verts_union, verts_label, verts_label]
  have hun_card : (VA ∪ VB).card = orderOfRow cA + orderOfRow cB - 2 := by
    rw [hun, card_range, hord]
  have hsub_inter : {fA uA, fA vA} ⊆ VA ∩ VB := by
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · refine mem_inter.mpr ⟨mem_image_of_mem fA (by rw [hvA, mem_range]; exact huA), ?_⟩
      rw [heq1]
      exact mem_image_of_mem fB (by rw [hvB, mem_range]; exact huB)
    · refine mem_inter.mpr ⟨mem_image_of_mem fA (by rw [hvA, mem_range]; exact hvA'), ?_⟩
      rw [heq2]
      exact mem_image_of_mem fB (by rw [hvB, mem_range]; exact hvB')
  have hinter_ge : 2 ≤ (VA ∩ VB).card := by
    have h2 : ({fA uA, fA vA} : Finset ℕ).card = 2 := card_pair_eq_two_iff.mpr hne
    exact h2 ▸ card_le_card hsub_inter
  have hVA_le : VA.card ≤ orderOfRow cA :=
    (card_image_le (s := verts (graphOf cA)) (f := fA)).trans_eq (by rw [hvA, card_range])
  have hVB_le : VB.card ≤ orderOfRow cB :=
    (card_image_le (s := verts (graphOf cB)) (f := fB)).trans_eq (by rw [hvB, card_range])
  have hci := card_union_add_card_inter VA VB
  have huvA_ne : uA ≠ vA := fun h => hne (congrArg fA h)
  have huvB_ne : uB ≠ vB := fun h => hne (by rw [heq1, heq2, h])
  have h2leA : 2 ≤ orderOfRow cA := by omega
  have h2leB : 2 ≤ orderOfRow cB := by omega
  have hVA_eq : VA.card = (verts (graphOf cA)).card := by rw [hvA, card_range]; omega
  have hVB_eq : VB.card = (verts (graphOf cB)).card := by rw [hvB, card_range]; omega
  have hinter_eq : (VA ∩ VB).card = 2 := by omega
  have hinjA : Set.InjOn fA (verts (graphOf cA)) := card_image_iff.mp hVA_eq
  have hinjB : Set.InjOn fB (verts (graphOf cB)) := card_image_iff.mp hVB_eq
  have hinter_exact : VA ∩ VB = {fA uA, fA vA} :=
    (eq_of_subset_of_card_le hsub_inter (by rw [hinter_eq, card_pair_eq_two_iff.mpr hne])).symm
  have hdis : Disjoint (relabel fA (graphOf cA)) (relabel fB (graphOf cB)) := by
    have hcA := label_card hinjA
    have hcB := label_card hinjB
    have hcu := card_union_add_card_inter (relabel fA (graphOf cA)) (relabel fB (graphOf cB))
    rw [hrel, hmD, hcnt, hcA, hcB, hmA, hmB] at hcu
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨hinjA, hinjB, ?_, hdis⟩
  rw [verts_label, verts_label]
  exact hinter_exact

end BESPi8
