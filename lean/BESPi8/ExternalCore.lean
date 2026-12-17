module

public import BESPi8.InternalClosure

@[expose] public section

namespace BESPi8
open Finset

def orbU (r : ℕ) : ℕ := r % 32
def orbV (r : ℕ) : ℕ := (r >>> 5) % 32
def orbIdx (r : ℕ) : ℕ := r >>> 10
def orbCode (r : ℕ) : ℕ := c1Tree.get (orbIdx r)

def compatMasks (s t : ℕ) : Bool :=
  !(s.testBit 0 && t.testBit 6) &&
  !(s.testBit 1 && t.testBit 5) &&
  !(s.testBit 2 && t.testBit 4) &&
  !(s.testBit 3 && t.testBit 3) &&
  !(s.testBit 4 && t.testBit 2) &&
  !(s.testBit 5 && t.testBit 1) &&
  !(s.testBit 6 && t.testBit 0)

theorem compatMasks_of_avoids_eight {s t : ℕ} {A B : Finset ℕ}
    (hs : ∀ j, 1 ≤ j → j ≤ 7 → s.testBit (j - 1) = true → j ∈ A)
    (ht : ∀ j, 1 ≤ j → j ≤ 7 → t.testBit (j - 1) = true → j ∈ B)
    (havoid : ∀ a ∈ A, ∀ b ∈ B, a + b ≠ 8) :
    compatMasks s t = true := by
  have hkill (j : ℕ) (h1 : 1 ≤ j) (h7 : j ≤ 7) :
      !(s.testBit (j - 1) && t.testBit (7 - j)) = true := by
    cases hsb : s.testBit (j - 1) with
    | false => rfl
    | true =>
      cases htb : t.testBit (7 - j) with
      | false => rfl
      | true =>
        have ha : j ∈ A := hs j h1 h7 hsb
        have hb : 8 - j ∈ B := ht (8 - j) (by omega) (by omega) (by
          have : 8 - j - 1 = 7 - j := by omega
          rw [this]; exact htb)
        exact (havoid j ha (8 - j) hb (by omega)).elim
  unfold compatMasks
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hkill 1 (by decide) (by decide)
  · exact hkill 2 (by decide) (by decide)
  · exact hkill 3 (by decide) (by decide)
  · exact hkill 4 (by decide) (by decide)
  · exact hkill 5 (by decide) (by decide)
  · exact hkill 6 (by decide) (by decide)
  · exact hkill 7 (by decide) (by decide)

def OrbRepValid (s r : ℕ) : Prop :=
  orbU r < orbV r ∧ orbV r < orderOfRow (orbCode r) ∧
  ∀ j, 1 ≤ j → j ≤ 7 → s.testBit (j - 1) = true →
    Claim (graphOf (orbCode r)) {orbU r, orbV r} j

def orbRepOK (s r wpack : ℕ) : Bool :=
  let c := orbCode r
  let u := orbU r
  let v := orbV r
  let ems := rowEdgeMasks c
  decide (u < v ∧ v < orderOfRow c ∧ orderOfRow c ≤ 21) &&
  allBelow 7 fun k =>
    if s.testBit k then
      fastClaimOK ems u v (k + 1) ((wpack >>> (20 * k)) % 1048576)
    else true

theorem orbRepOK_sound (s r wpack : ℕ) (h : orbRepOK s r wpack = true) :
    OrbRepValid s r := by
  simp only [orbRepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨huv, hv, hn21⟩, hall⟩ := h
  refine ⟨huv, hv, fun j hj1 hj7 hbit => ?_⟩
  have hk := allBelow_sound hall (j - 1) (by omega)
  simp only [hbit, ↓reduceIte] at hk
  have hraw := c1_rawOK (orbIdx r)
  have hj_eq : j - 1 + 1 = j := by omega
  rw [hj_eq] at hk
  exact fastClaimOK_sound hraw hn21 hk

def ExtGluingDir (rA rB : ℕ) (flip : Bool) : Prop :=
  let cA := orbCode rA; let uA := orbU rA; let vA := orbV rA
  let cB := orbCode rB; let uB := orbU rB; let vB := orbV rB
  let qB0 := if flip then vB else uB
  let qB1 := if flip then uB else vB
  ∃ d ∈ C1, ∃ fA fB : ℕ → ℕ,
    orderOfRow d = orderOfRow cA + orderOfRow cB - 2 ∧
    edgeCount d = edgeCount cA + edgeCount cB ∧
    fA uA = fB qB0 ∧ fA vA = fB qB1 ∧ fA uA ≠ fA vA ∧
    relabel fA (graphOf cA) ∪ relabel fB (graphOf cB) = graphOf d

def ExtGluingBoth (rA rB : ℕ) : Prop :=
  ExtGluingDir rA rB false ∧ ExtGluingDir rA rB true

theorem extGluingBoth_symm (rA rB : ℕ) (h : ExtGluingBoth rA rB) : ExtGluingBoth rB rA := by
  obtain ⟨⟨d0, hd0, fA0, fB0, ho0, hc0, h10, h20, hne0, hrel0⟩,
          ⟨d1, hd1, fA1, fB1, ho1, hc1, h11, h21, hne1, hrel1⟩⟩ := h
  simp only [Bool.false_eq_true, ↓reduceIte] at h10 h20
  simp only [↓reduceIte] at h11 h21
  refine ⟨⟨d0, hd0, fB0, fA0, by omega, by omega, h10.symm, h20.symm, ?_, ?_⟩,
          ⟨d1, hd1, fB1, fA1, by omega, by omega, h21.symm, h11.symm, ?_, ?_⟩⟩
  · rw [← h10, ← h20]; exact hne0
  · rw [union_comm]; exact hrel0
  · rw [← h21, ← h11]; exact hne1.symm
  · rw [union_comm]; exact hrel1

def extDirOK (rA rB : ℕ) (flip : Bool) (z : ℕ × ℕ × ℕ) : Bool :=
  let cA := orbCode rA; let uA := orbU rA; let vA := orbV rA
  let cB := orbCode rB; let uB := orbU rB; let vB := orbV rB
  let qB0 := if flip then vB else uB
  let qB1 := if flip then uB else vB
  let d := c1Tree.get z.1
  let fA := subst5 z.2.1
  let fB := subst5 z.2.2
  (orderOfRow d == orderOfRow cA + orderOfRow cB - 2) &&
  (edgeCount d == edgeCount cA + edgeCount cB) &&
  (fA uA == fB qB0) && (fA vA == fB qB1) && (fA uA != fA vA) &&
  relabelUnionEq fA (rawEdges cA) fB (rawEdges cB) (rawEdges d)

theorem extDirOK_sound {rA rB : ℕ} {flip : Bool} {z : ℕ × ℕ × ℕ}
    (h : extDirOK rA rB flip z = true) : ExtGluingDir rA rB flip := by
  simp only [extDirOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨hord, hcnt⟩, h1⟩, h2⟩, hne⟩, hrel⟩ := h
  exact ⟨c1Tree.get z.1, c1Tree_mem z.1, subst5 z.2.1, subst5 z.2.2,
    hord, hcnt, h1, h2, hne, relabelUnionEq_sound hrel⟩

def extBothOK (rA rB : ℕ) (w : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  extDirOK rA rB false w.1 && extDirOK rA rB true w.2

theorem extBothOK_sound (rA rB : ℕ) (w : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
    (h : extBothOK rA rB w = true) : ExtGluingBoth rA rB := by
  rw [extBothOK, Bool.and_eq_true] at h
  exact ⟨extDirOK_sound h.1, extDirOK_sound h.2⟩

-- Bit-clearing helper for orbit coverage checks.
def clearBitNat (lm k : ℕ) : ℕ :=
  if lm.testBit k then lm ^^^ (1 <<< k) else lm

theorem clearBitNat_testBit (lm k i : ℕ) :
    (clearBitNat lm k).testBit i = (decide (i ≠ k) && lm.testBit i) := by
  unfold clearBitNat
  by_cases hk : lm.testBit k = true
  · simp only [hk, ↓reduceIte, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik, Ne.symm hik]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik]

def checkKilled (ems : List ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, lm => some lm
  | k + 1, pack, lm =>
    let entry := pack % 281474976710656
    let x := entry % 32
    let y := (entry >>> 5) % 32
    let w6 := (entry >>> 10) % 524288
    let w7 := (entry >>> 29) % 524288
    if fastClaimOK ems x y 6 w6 && fastClaimOK ems x y 7 w7 then
      checkKilled ems k (pack >>> 48) (clearBitNat lm (32 * y + x))
    else none

theorem checkKilled_sound {c k pack lm lm' : ℕ}
    (hraw : rawOK (orderOfRow c) (rawEdges c) = true)
    (hn21 : orderOfRow c ≤ 21)
    (h : checkKilled (rowEdgeMasks c) k pack lm = some lm')
    {x y : ℕ} (hx : x < 32)
    (hbit : lm.testBit (32 * y + x) = true)
    (hcleared : lm'.testBit (32 * y + x) = false) :
    Claim (graphOf c) {x, y} 6 ∧ Claim (graphOf c) {x, y} 7 := by
  induction k generalizing pack lm with
  | zero =>
    simp only [checkKilled, Option.some.injEq] at h
    subst h
    rw [hbit] at hcleared
    contradiction
  | succ k ih =>
    unfold checkKilled at h
    dsimp only at h
    split at h
    next hok =>
      rw [Bool.and_eq_true] at hok
      set entry := pack % 281474976710656
      set x' := entry % 32
      set y' := (entry >>> 5) % 32
      set w6 := (entry >>> 10) % 524288
      set w7 := (entry >>> 29) % 524288
      by_cases heq : 32 * y + x = 32 * y' + x'
      · have hx' : x' < 32 := Nat.mod_lt _ (by decide)
        have hxy_eq : x = x' ∧ y = y' := by omega
        rw [hxy_eq.1, hxy_eq.2]
        exact ⟨fastClaimOK_sound hraw hn21 hok.1, fastClaimOK_sound hraw hn21 hok.2⟩
      · apply ih h
        rw [clearBitNat_testBit, decide_eq_true heq, Bool.true_and]
        exact hbit
    · simp at h

end BESPi8
