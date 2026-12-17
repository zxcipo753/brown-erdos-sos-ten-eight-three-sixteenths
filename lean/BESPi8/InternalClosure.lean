module

public import BESPi8.C1Tree

@[expose] public section

namespace BESPi8
open Finset

-- Fast 3-lookup 21-bit popcount and pre-extracted edge-mask evaluation.
def pop7 (x : ℕ) : ℕ :=
  (0x76656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * x)) % 16

def pop21 (vb : ℕ) : ℕ :=
  pop7 (vb % 128) + pop7 ((vb >>> 7) % 128) + pop7 ((vb >>> 14) % 128)

theorem pop7_eq (x : ℕ) (hx : x < 128) : pop7 x = popBits 7 x := by
  have h : (List.range 128).all (fun k => pop7 k == popBits 7 k) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h x (List.mem_range.mpr hx))

theorem popBits_mod (a vb : ℕ) : popBits a (vb % 2 ^ a) = popBits a vb := by
  have haux : ∀ k ≤ a, popBits k (vb % 2 ^ a) = popBits k vb := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [popBits, ih (Nat.le_of_succ_le hk), Nat.testBit_mod_two_pow,
        decide_eq_true (Nat.lt_of_succ_le hk), Bool.true_and]
  exact haux a le_rfl

theorem popBits_add (a b vb : ℕ) :
    popBits (a + b) vb = popBits a (vb % 2 ^ a) + popBits b (vb >>> a) := by
  induction b with
  | zero => rw [Nat.add_zero, popBits, Nat.add_zero, popBits_mod]
  | succ b ih =>
    rw [← Nat.add_assoc, popBits, popBits, ih, Nat.testBit_shiftRight, Nat.add_comm a b]
    omega

theorem pop21_eq_popBits (vb : ℕ) : pop21 vb = popBits 21 vb := by
  have h1 : popBits 21 vb = popBits 14 (vb % 2 ^ 14) + popBits 7 (vb >>> 14) :=
    popBits_add 14 7 vb
  have h2 : popBits 14 (vb % 2 ^ 14) =
      popBits 7 ((vb % 2 ^ 14) % 2 ^ 7) + popBits 7 ((vb % 2 ^ 14) >>> 7) :=
    popBits_add 7 7 (vb % 2 ^ 14)
  have hm1 : (vb % 2 ^ 14) % 2 ^ 7 = vb % 128 := by
    rw [Nat.mod_mod_of_dvd vb (by decide : 2 ^ 7 ∣ 2 ^ 14)]; rfl
  have hm2 : (vb % 2 ^ 14) >>> 7 = (vb >>> 7) % 128 := by
    simp only [Nat.shiftRight_eq_div_pow]
    have hdiv : (vb % (2 ^ 7 * 2 ^ 7)) / 2 ^ 7 = (vb / 2 ^ 7) % 2 ^ 7 := by
      rw [Nat.mod_mul_left_div_self]
    simpa [show (2 ^ 14 : ℕ) = 2 ^ 7 * 2 ^ 7 by decide] using hdiv
  have hm3 : popBits 7 (vb >>> 14) = popBits 7 ((vb >>> 14) % 128) := (popBits_mod 7 _).symm
  rw [h1, h2, hm1, hm2, hm3]
  unfold pop21
  rw [pop7_eq _ (Nat.mod_lt _ (by decide)), pop7_eq _ (Nat.mod_lt _ (by decide)),
      pop7_eq _ (Nat.mod_lt _ (by decide))]

theorem popBits_eq_of_high_zero {n m vb : ℕ} (hnm : n ≤ m)
    (hz : ∀ k, n ≤ k → vb.testBit k = false) :
    popBits m vb = popBits n vb := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases he : n = m + 1
    · subst he; rfl
    · rw [popBits, ih (by omega), hz m (by omega)]
      simp

def edgeMaskOf (c i : ℕ) : ℕ :=
  let t := c >>> (10 + 15 * i)
  (1 <<< (t % 32)) ||| (1 <<< ((t >>> 5) % 32)) ||| (1 <<< ((t >>> 10) % 32))

theorem edgeMaskOf_testBit (c i v : ℕ) :
    (edgeMaskOf c i).testBit v = true ↔ v ∈ edgeOfCode c i := by
  unfold edgeMaskOf edgeOfCode
  rw [Nat.testBit_or, Nat.testBit_or]
  simp only [Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
    decide_eq_true_eq, mem_insert, mem_singleton]
  grind

def edgeMasksAux (c : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | i + 1, acc => edgeMasksAux c i (edgeMaskOf c i :: acc)

def rowEdgeMasks (c : ℕ) : List ℕ := edgeMasksAux c (edgeCount c) []

theorem edgeMasksAux_eq (c : ℕ) (k : ℕ) (acc : List ℕ) :
    edgeMasksAux c k acc = (List.range k).map (edgeMaskOf c) ++ acc := by
  induction k generalizing acc with
  | zero => simp [edgeMasksAux]
  | succ k ih =>
    rw [edgeMasksAux, ih, List.range_succ, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

theorem rowEdgeMasks_eq (c : ℕ) :
    rowEdgeMasks c = (List.range' 0 (edgeCount c)).map (edgeMaskOf c) := by
  rw [rowEdgeMasks, edgeMasksAux_eq, List.append_nil, List.range_eq_range']

def evalMaskList (w ec vb : ℕ) : List ℕ → ℕ × ℕ
  | [] => (ec, vb)
  | em :: ems =>
    if w == 0 then (ec, vb)
    else if w % 2 == 1 then evalMaskList (w / 2) (ec + 1) (vb ||| em) ems
    else evalMaskList (w / 2) ec vb ems

theorem shiftRight_zero_testBit {w i j : ℕ} (hz : w >>> i = 0) (hij : i ≤ j) :
    w.testBit j = false := by
  have h1 : w >>> j = 0 := by
    rw [show j = i + (j - i) by omega, Nat.shiftRight_add, hz, Nat.zero_shiftRight]
  rw [Nat.testBit, h1]
  rfl

theorem shiftRight_mod_two_eq_testBit (w i : ℕ) :
    ((w >>> i) % 2 == 1) = w.testBit i := by
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (w >>> i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (w >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have : k = 0 := by omega
    subst this; rfl

theorem evalMaskList_spec (c w : ℕ) (k : ℕ) :
    ∀ (i ec vb : ℕ),
      (evalMaskList (w >>> i) ec vb ((List.range' i k).map (edgeMaskOf c))).1 =
        ec + ((List.range' i k).filter (fun j => w.testBit j)).length ∧
      ∀ v, (evalMaskList (w >>> i) ec vb ((List.range' i k).map (edgeMaskOf c))).2.testBit v = true ↔
        vb.testBit v = true ∨ ∃ j, i ≤ j ∧ j < i + k ∧ w.testBit j = true ∧ v ∈ edgeOfCode c j := by
  induction k with
  | zero =>
    intro i ec vb
    refine ⟨by simp [evalMaskList], fun v => ?_⟩
    simp only [List.range'_zero, List.map_nil, evalMaskList]
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨_, h1, h2, _⟩ => by omega)⟩
  | succ k ih =>
    intro i ec vb
    rw [List.range'_succ, List.map_cons, evalMaskList]
    by_cases hz : (w >>> i == 0) = true
    · simp only [hz, ↓reduceIte]
      have hz0 : w >>> i = 0 := beq_iff_eq.mp hz
      have hfilt : (i :: List.range' (i + 1) k).filter (fun j => w.testBit j) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        have hij : i ≤ j := by
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact le_rfl
          · obtain ⟨m, _, rfl⟩ := List.mem_range'.mp hj'; omega
        simp [shiftRight_zero_testBit hz0 hij]
      rw [hfilt]
      refine ⟨by simp, fun v => ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨j, hij, _, htb, _⟩)
        · exact h
        · rw [shiftRight_zero_testBit hz0 hij] at htb; contradiction
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hdiv : (w >>> i) / 2 = w >>> (i + 1) := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv, shiftRight_mod_two_eq_testBit, List.filter_cons]
      by_cases hbi : w.testBit i = true
      · simp only [hbi, ↓reduceIte, List.length_cons]
        obtain ⟨h1, h2⟩ := ih (i + 1) (ec + 1) (vb ||| edgeMaskOf c i)
        refine ⟨by omega, fun v => ?_⟩
        rw [h2 v, Nat.testBit_or, Bool.or_eq_true, edgeMaskOf_testBit]
        constructor
        · rintro ((hv | he) | ⟨j, hj1, hj2, htb, hv⟩)
          · exact Or.inl hv
          · exact Or.inr ⟨i, le_rfl, by omega, hbi, he⟩
          · exact Or.inr ⟨j, by omega, by omega, htb, hv⟩
        · rintro (hv | ⟨j, hj1, hj2, htb, hv⟩)
          · exact Or.inl (Or.inl hv)
          · by_cases hji : j = i
            · subst hji; exact Or.inl (Or.inr hv)
            · exact Or.inr ⟨j, by omega, by omega, htb, hv⟩
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih (i + 1) ec vb
        refine ⟨h1, fun v => ?_⟩
        rw [h2 v]
        constructor
        · rintro (hv | ⟨j, hj1, hj2, htb, hv⟩)
          · exact Or.inl hv
          · exact Or.inr ⟨j, by omega, by omega, htb, hv⟩
        · rintro (hv | ⟨j, hj1, hj2, htb, hv⟩)
          · exact Or.inl hv
          · by_cases hji : j = i
            · subst hji; exact (hbi htb).elim
            · exact Or.inr ⟨j, by omega, by omega, htb, hv⟩

theorem evalMaskList_card_and_verts {c w : ℕ}
    (hraw : rawOK (orderOfRow c) (rawEdges c) = true) (hn21 : orderOfRow c ≤ 21) :
    let r := evalMaskList w 0 0 (rowEdgeMasks c)
    r.1 = (subsetOfMask c w (edgeCount c)).card ∧
    (∀ v, r.2.testBit v = true ↔ v ∈ verts (subsetOfMask c w (edgeCount c))) ∧
    pop21 r.2 = (verts (subsetOfMask c w (edgeCount c))).card := by
  obtain ⟨hd, hv, _, _⟩ := rawOK_sound hraw
  have hspec := evalMaskList_spec c w (edgeCount c) 0 0 0
  rw [Nat.shiftRight_zero, ← rowEdgeMasks_eq] at hspec
  obtain ⟨h1, h2⟩ := hspec
  set r := evalMaskList w 0 0 (rowEdgeMasks c)
  have hcard : r.1 = (subsetOfMask c w (edgeCount c)).card := by
    rw [h1, Nat.zero_add, subsetOfMask,
        card_image_of_injOn ((edgeOfCode_injOn hd).mono (by exact_mod_cast filter_subset _ _))]
    have hreq : List.range' 0 (edgeCount c) = List.range (edgeCount c) :=
      (List.range_eq_range').symm
    rw [hreq]
    have hnodup : ((List.range (edgeCount c)).filter (fun j => w.testBit j)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext j
    simp [List.mem_toFinset, List.mem_range]
  have hvb : ∀ v, r.2.testBit v = true ↔ v ∈ verts (subsetOfMask c w (edgeCount c)) := by
    intro v
    rw [h2 v]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.zero_add, Nat.zero_le, true_and]
    constructor
    · rintro ⟨j, hj, htb, hvj⟩
      exact mem_biUnion.mpr ⟨edgeOfCode c j,
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hj, htb⟩), hvj⟩
    · intro hvS
      obtain ⟨e, he, hve⟩ := mem_biUnion.mp hvS
      obtain ⟨j, hj, rfl⟩ := mem_image.mp he
      obtain ⟨hjr, htb⟩ := mem_filter.mp hj
      exact ⟨j, mem_range.mp hjr, htb, hve⟩
  have hpop : pop21 r.2 = (verts (subsetOfMask c w (edgeCount c))).card := by
    rw [pop21_eq_popBits, popBits_eq_of_high_zero hn21, popBits_eq_card]
    · congr 1
      ext v
      rw [mem_filter, mem_range, hvb]
      constructor
      · exact And.right
      · intro hvS
        have hvG : v ∈ verts (graphOf c) := verts_mono (subsetOfMask_sub le_rfl) hvS
        rw [hv, mem_range] at hvG
        exact ⟨hvG, hvS⟩
    · intro k hk
      cases hb : r.2.testBit k with
      | false => rfl
      | true =>
        have hvS := (hvb k).mp hb
        have hvG := verts_mono (subsetOfMask_sub le_rfl) hvS
        rw [hv, mem_range] at hvG
        omega
  exact ⟨hcard, hvb, hpop⟩

def fastClaimOK (ems : List ℕ) (x y j w : ℕ) : Bool :=
  let r := evalMaskList w 0 0 ems
  (r.1 == j) && ((r.2 >>> x) % 2 == 1) && ((r.2 >>> y) % 2 == 1) &&
    decide (pop21 r.2 ≤ j + 2)

theorem fastClaimOK_sound {c x y j w : ℕ}
    (hraw : rawOK (orderOfRow c) (rawEdges c) = true) (hn21 : orderOfRow c ≤ 21)
    (h : fastClaimOK (rowEdgeMasks c) x y j w = true) :
    Claim (graphOf c) {x, y} j := by
  obtain ⟨hcard, hvb, hpop⟩ := evalMaskList_card_and_verts (w := w) hraw hn21
  simp only [fastClaimOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hec, hbx⟩, hby⟩, hpc⟩ := h
  have hbx' : (evalMaskList w 0 0 (rowEdgeMasks c)).2.testBit x = true := by
    rw [← shiftRight_mod_two_eq_testBit]; exact beq_iff_eq.mpr hbx
  have hby' : (evalMaskList w 0 0 (rowEdgeMasks c)).2.testBit y = true := by
    rw [← shiftRight_mod_two_eq_testBit]; exact beq_iff_eq.mpr hby
  have hx := (hvb x).mp hbx'
  have hy := (hvb y).mp hby'
  refine ⟨subsetOfMask c w (edgeCount c), subsetOfMask_sub le_rfl, hcard.symm.trans hec, ?_⟩
  have hun : {x, y} ∪ verts (subsetOfMask c w (edgeCount c)) =
      verts (subsetOfMask c w (edgeCount c)) :=
    union_eq_right.mpr (insert_subset hx (singleton_subset_iff.mpr hy))
  rw [hun, ← hpop]
  exact hpc

def fastKillOK (ems : List ℕ) (x y w : ℕ) : Bool :=
  let r := evalMaskList w 0 0 ems
  let pc := pop21 r.2
  ((r.2 >>> x) % 2 == 1) && ((r.2 >>> y) % 2 == 1) &&
    ((decide (1 ≤ r.1 ∧ r.1 ≤ 7) && decide (pc ≤ r.1 + 2)) ||
     ((r.1 == 8) && decide (pc ≤ 11)))

theorem fastKillOK_sound {c x y w : ℕ}
    (hraw : rawOK (orderOfRow c) (rawEdges c) = true) (hn21 : orderOfRow c ≤ 21)
    (h : fastKillOK (rowEdgeMasks c) x y w = true) :
    (∃ j, 1 ≤ j ∧ j ≤ 7 ∧ Claim (graphOf c) {x, y} j) ∨
    (∃ S ⊆ graphOf c, S.card = 8 ∧ x ∈ verts S ∧ y ∈ verts S ∧ (verts S).card ≤ 11) := by
  obtain ⟨hcard, hvb, hpop⟩ := evalMaskList_card_and_verts (w := w) hraw hn21
  simp only [fastKillOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hbx, hby⟩, hcase⟩ := h
  have hbx' : (evalMaskList w 0 0 (rowEdgeMasks c)).2.testBit x = true := by
    rw [← shiftRight_mod_two_eq_testBit]; exact beq_iff_eq.mpr hbx
  have hby' : (evalMaskList w 0 0 (rowEdgeMasks c)).2.testBit y = true := by
    rw [← shiftRight_mod_two_eq_testBit]; exact beq_iff_eq.mpr hby
  have hx := (hvb x).mp hbx'
  have hy := (hvb y).mp hby'
  have hun : {x, y} ∪ verts (subsetOfMask c w (edgeCount c)) =
      verts (subsetOfMask c w (edgeCount c)) :=
    union_eq_right.mpr (insert_subset hx (singleton_subset_iff.mpr hy))
  rcases hcase with ⟨⟨h1, h7⟩, hpc⟩ | ⟨h8, hpc⟩
  · left
    refine ⟨(evalMaskList w 0 0 (rowEdgeMasks c)).1, h1, h7,
      subsetOfMask c w (edgeCount c), subsetOfMask_sub le_rfl, hcard.symm, ?_⟩
    rw [hun, ← hpop]
    exact hpc
  · right
    refine ⟨subsetOfMask c w (edgeCount c), subsetOfMask_sub le_rfl, hcard.symm.trans h8,
      hx, hy, ?_⟩
    rw [← hpop]
    exact hpc

-- Internal closure specification and fast sequential checker.
def InternalPairClosed (c x y : ℕ) : Prop :=
  (∃ j, 1 ≤ j ∧ j ≤ 7 ∧ Claim (graphOf c) {x, y} j) ∨
  (∃ S ⊆ graphOf c, S.card = 8 ∧ x ∈ verts S ∧ y ∈ verts S ∧ (verts S).card ≤ 11) ∨
  (∃ d ∈ C1, ∃ p : ℕ → ℕ,
    orderOfRow d = orderOfRow c - 1 ∧
    edgeCount d = edgeCount c ∧
    p x = p y ∧
    relabel p (graphOf c) = graphOf d)

def InternalClosed (c : ℕ) : Prop :=
  ∀ x y, x < y → y < orderOfRow c → InternalPairClosed c x y

abbrev IntRowWit := ℕ × List (ℕ × ℕ)

def allBelow (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allBelow k f && f k

theorem allBelow_sound {n : ℕ} {f : ℕ → Bool} (h : allBelow n f = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = k
    · exact he ▸ h.2
    · exact ih h.1 i (by omega)

def intValidEntryOK (c x y : ℕ) (e : ℕ × ℕ) : Bool :=
  let ex := e.1 % 32
  let ey := (e.1 >>> 5) % 32
  if ex == x && ey == y then
    let tidx := e.1 >>> 10
    let perm5 := e.2
    let d := c1Tree.get tidx
    let p := subst5 perm5
    (orderOfRow d == orderOfRow c - 1) &&
    (edgeCount d == edgeCount c) &&
    (p x == p y) &&
    relabelEq p (rawEdges c) (rawEdges d)
  else false

theorem intValidEntryOK_sound {c x y : ℕ} {e : ℕ × ℕ} (h : intValidEntryOK c x y e = true) :
    ∃ d ∈ C1, ∃ p : ℕ → ℕ,
      orderOfRow d = orderOfRow c - 1 ∧
      edgeCount d = edgeCount c ∧
      p x = p y ∧
      relabel p (graphOf c) = graphOf d := by
  unfold intValidEntryOK at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hord, hcnt⟩, hpxy⟩, hrel⟩ := h
    exact ⟨c1Tree.get (e.1 >>> 10), c1Tree_mem _, subst5 e.2, hord, hcnt, hpxy,
      relabelEq_sound hrel⟩
  · simp at h

def checkPairsX (c : ℕ) (ems : List ℕ) (valids : List (ℕ × ℕ)) (y : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, pack => some pack
  | rem + 1, x, pack =>
    let w := pack % 1048576
    let ok := if w != 0 then fastKillOK ems x y w else valids.any (intValidEntryOK c x y)
    if ok then checkPairsX c ems valids y rem (x + 1) (pack >>> 20) else none

def checkPairsY (c : ℕ) (ems : List ℕ) (valids : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, y, pack =>
    match checkPairsX c ems valids y y 0 pack with
    | none => false
    | some pack' => checkPairsY c ems valids rem (y + 1) pack'

theorem checkPairsX_sound {c y : ℕ} {valids : List (ℕ × ℕ)}
    (hraw : rawOK (orderOfRow c) (rawEdges c) = true) (hn21 : orderOfRow c ≤ 21) :
    ∀ {rem x pack pack' : ℕ},
      checkPairsX c (rowEdgeMasks c) valids y rem x pack = some pack' →
      ∀ z, x ≤ z → z < x + rem → InternalPairClosed c z y := by
  intro rem
  induction rem with
  | zero => intro x pack pack' _ z hz1 hz2; omega
  | succ rem ih =>
    intro x pack pack' h z hz1 hz2
    unfold checkPairsX at h
    dsimp only at h
    set w := pack % 1048576
    set ok := if (w != 0) = true then fastKillOK (rowEdgeMasks c) x y w
              else valids.any (intValidEntryOK c x y)
    by_cases hok : ok = true
    · simp only [hok, ↓reduceIte] at h
      by_cases hzx : z = x
      · subst hzx
        dsimp only [ok] at hok
        split at hok
        · rcases fastKillOK_sound hraw hn21 hok with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · rw [List.any_eq_true] at hok
          obtain ⟨e, _, he⟩ := hok
          exact Or.inr (Or.inr (intValidEntryOK_sound he))
      · exact ih h z (by omega) (by omega)
    · simp [hok] at h

theorem checkPairsY_sound {c : ℕ} {valids : List (ℕ × ℕ)}
    (hraw : rawOK (orderOfRow c) (rawEdges c) = true) (hn21 : orderOfRow c ≤ 21) :
    ∀ {rem y pack : ℕ},
      checkPairsY c (rowEdgeMasks c) valids rem y pack = true →
      ∀ x z, y ≤ z → z < y + rem → x < z → InternalPairClosed c x z := by
  intro rem
  induction rem with
  | zero => intro y pack _ x z hz1 hz2 _; omega
  | succ rem ih =>
    intro y pack h x z hz1 hz2 hxz
    unfold checkPairsY at h
    cases hx : checkPairsX c (rowEdgeMasks c) valids y y 0 pack with
    | none => simp [hx] at h
    | some pack' =>
      simp only [hx] at h
      by_cases hzy : z = y
      · subst hzy
        exact checkPairsX_sound hraw hn21 hx x (Nat.zero_le _) (by omega)
      · exact ih h x z (by omega) (by omega) hxz

def intRowOK (c : ℕ) (wit : IntRowWit) : Bool :=
  let n := orderOfRow c
  decide (n ≤ 21) && checkPairsY c (rowEdgeMasks c) wit.2 n 0 wit.1

theorem intRowOK_sound (c : ℕ) (wit : IntRowWit) (h : intRowOK c wit = true) :
    rawOK (orderOfRow c) (rawEdges c) = true → InternalClosed c := by
  intro hraw x y hxy hy
  rw [intRowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact checkPairsY_sound hraw h.1 h.2 x y (Nat.zero_le _) (by omega) hxy

end BESPi8
