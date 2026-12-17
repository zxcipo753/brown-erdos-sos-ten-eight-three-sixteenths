module

public import BESPi8.OrbitReps

@[expose] public section

namespace BESPi8
open Finset

def OrbPairClosed (c x y : ℕ) : Prop :=
  low (mask (graphOf c) {x, y}) = true →
  (Claim (graphOf c) {x, y} 6 ∧ Claim (graphOf c) {x, y} 7) ∨
  (∃ s t oidx, orbTreeOf s = some t ∧
    let r := t.get oidx
    orbCode r = c ∧
    ∃ aut : ℕ → ℕ, Set.InjOn aut (verts (graphOf c)) ∧
      relabel aut (graphOf c) = graphOf c ∧
      ({x, y} : Finset ℕ).image aut = {orbU r, orbV r})

def OrbRowClosed (c : ℕ) : Prop :=
  ∀ x y, x < y → y < orderOfRow c → OrbPairClosed c x y

abbrev OrbRowWit := ℕ × ℕ × List (ℕ × ℕ)

def checkCompat (c : ℕ) : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], lm => some lm
  | (metaVal, aut5) :: rest, lm =>
    let x := metaVal % 32
    let y := (metaVal >>> 5) % 32
    let s := (metaVal >>> 10) % 128
    let oidx := metaVal >>> 17
    match orbTreeOf s with
    | none => none
    | some t =>
      let r := t.get oidx
      let aut := subst5 aut5
      let ru := orbU r
      let rv := orbV r
      if (orbCode r == c) &&
         ((aut x == ru && aut y == rv) || (aut x == rv && aut y == ru)) &&
         relabelEq aut (rawEdges c) (rawEdges c) then
        checkCompat c rest (clearBitNat lm (32 * y + x))
      else none

theorem checkCompat_sound {c : ℕ} {xs : List (ℕ × ℕ)} {lm lm' : ℕ}
    (hv : verts (graphOf c) = range (orderOfRow c))
    (h : checkCompat c xs lm = some lm')
    {x y : ℕ} (hx : x < 32)
    (hbit : lm.testBit (32 * y + x) = true)
    (hcleared : lm'.testBit (32 * y + x) = false) :
    ∃ s t oidx, orbTreeOf s = some t ∧
      let r := t.get oidx
      orbCode r = c ∧
      ∃ aut : ℕ → ℕ, Set.InjOn aut (verts (graphOf c)) ∧
        relabel aut (graphOf c) = graphOf c ∧
        ({x, y} : Finset ℕ).image aut = {orbU r, orbV r} := by
  induction xs generalizing lm with
  | nil =>
    simp only [checkCompat, Option.some.injEq] at h
    subst h
    rw [hbit] at hcleared
    contradiction
  | cons entry rest ih =>
    rcases entry with ⟨metaVal, aut5⟩
    unfold checkCompat at h
    dsimp only at h
    set x' := metaVal % 32
    set y' := (metaVal >>> 5) % 32
    set s := (metaVal >>> 10) % 128
    set oidx := metaVal >>> 17
    cases htree : orbTreeOf s with
    | none => simp [htree] at h
    | some t =>
      simp only [htree] at h
      split at h
      next hok =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨hcode, hpair⟩, hrel⟩ := hok
        by_cases heq : 32 * y + x = 32 * y' + x'
        · have hx' : x' < 32 := Nat.mod_lt _ (by decide)
          have hxy_eq : x = x' ∧ y = y' := by omega
          rw [hxy_eq.1, hxy_eq.2]
          have hrel' := relabelEq_sound hrel
          have hinj := aut_injOn_of_relabelEq hv hrel'
          refine ⟨s, t, oidx, htree, hcode, subst5 aut5, hinj, hrel', ?_⟩
          rw [image_insert, image_singleton]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, pair_comm]
        · apply ih h
          rw [clearBitNat_testBit, decide_eq_true heq, Bool.true_and]
          exact hbit
      · simp at h

def orbRowOK (c : ℕ) (wit : OrbRowWit) : Bool :=
  if decide (orderOfRow c ≤ 21) then
    match checkKilled (rowEdgeMasks c) wit.1 wit.2.1 (lowMask c) with
    | none => false
    | some lm1 =>
      match checkCompat c wit.2.2 lm1 with
      | none => false
      | some lm2 => lm2 == 0
  else false

theorem orbRowOK_sound (c : ℕ) (wit : OrbRowWit) (h : orbRowOK c wit = true) :
    rawOK (orderOfRow c) (rawEdges c) = true → OrbRowClosed c := by
  intro hraw x y hxy hy hlow
  obtain ⟨_, hv, _, _⟩ := rawOK_sound hraw
  unfold orbRowOK at h
  split at h
  next hn21_b =>
    have hn21 : orderOfRow c ≤ 21 := of_decide_eq_true hn21_b
    cases hk : checkKilled (rowEdgeMasks c) wit.1 wit.2.1 (lowMask c) with
    | none => simp [hk] at h
    | some lm1 =>
      simp only [hk] at h
      cases hc : checkCompat c wit.2.2 lm1 with
      | none => simp [hc] at h
      | some lm2 =>
        simp only [hc, beq_iff_eq] at h
        subst h
        have hbit0 : (lowMask c).testBit (32 * y + x) = true :=
          lowMask_complete hraw hxy hlow
        have hx32 : x < 32 := lt_trans (lt_trans hxy hy) (Nat.mod_lt c (by decide))
        cases hbit1 : lm1.testBit (32 * y + x) with
        | false =>
          exact Or.inl (checkKilled_sound hraw hn21 hk hx32 hbit0 hbit1)
        | true =>
          exact Or.inr (checkCompat_sound hv hc hx32 hbit1 (by simp))
  · simp at h

end BESPi8
