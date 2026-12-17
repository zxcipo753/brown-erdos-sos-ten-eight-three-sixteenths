module

public import BESPi8.C1Tree

@[expose] public section

namespace BESPi8
open Finset

def R8PairBound (w : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ (ι : Type) (I : Finset ι) (s : ι → ℕ),
    (∀ i ∈ I, s i < 128) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → !(low (s i) && low (s j)) = true) →
    (∀ a : ι → ℕ, (∀ i ∈ I, picks (s i) (a i) = true) → (∑ i ∈ I, a i) ≠ 8) →
    (∑ i ∈ I, w (s i)) ≤ D

private def dbRow12 : ℕ := 0xa4194821840208086
private def dbRow754 : ℕ := 0x6288c50106120c02080a7
private def dbRow854 : ℕ := 0x39867308a41948218402080c8
private def dbRow1767 : ℕ := 0x20e241c26288c50106120c02080e9

private theorem dbRow12_mem : dbRow12 ∈ C1 := by
  have h : c1Tree.get 4910 = dbRow12 := rfl
  rw [← h]; exact c1Tree_mem 4910

private theorem dbRow754_mem : dbRow754 ∈ C1 := by
  have h : c1Tree.get 7906 = dbRow754 := rfl
  rw [← h]; exact c1Tree_mem 7906

private theorem dbRow854_mem : dbRow854 ∈ C1 := by
  have h : c1Tree.get 2359 = dbRow854 := rfl
  rw [← h]; exact c1Tree_mem 2359

private theorem dbRow1767_mem : dbRow1767 ∈ C1 := by
  have h : c1Tree.get 2477 = dbRow1767 := rfl
  rw [← h]; exact c1Tree_mem 2477

private theorem sum_by_mask (c : ℕ) (w : ℕ → ℝ)
    (hsupp : ∀ p ∈ pairs c, readMask c p < 128) :
    (∑ p ∈ pairs c, w (readMask c p)) =
      ∑ s ∈ range 128, (((pairs c).filter (fun p => readMask c p = s)).card : ℝ) * w s := by
  have hpart :
      (∑ s ∈ range 128, ∑ p ∈ (pairs c).filter (fun p => readMask c p = s), w (readMask c p)) =
        ∑ p ∈ pairs c, w (readMask c p) := by
    rw [← sum_fiberwise_of_maps_to (fun p hp => mem_range.mpr (hsupp p hp))]
  rw [← hpart]
  refine sum_congr rfl (fun s _ => ?_)
  have heq :
      (∑ p ∈ (pairs c).filter (fun p => readMask c p = s), w (readMask c p)) =
        ∑ _ ∈ (pairs c).filter (fun p => readMask c p = s), w s :=
    sum_congr rfl (fun p hp => congrArg w (mem_filter.mp hp).2)
  rw [heq, sum_const, nsmul_eq_mul]

private theorem row_local_eq (c : ℕ) (hc : c ∈ C1) (w : ℕ → ℝ) :
    (∑ p ∈ (verts (graphOf c)).powersetCard 2, w (mask (graphOf c) p)) =
      ∑ s ∈ range 128, (((pairs c).filter (fun p => readMask c p = s)).card : ℝ) * w s := by
  have hs := (catalogue_sound c hc).1
  rw [hs.2.2.1]
  have hrew : (∑ p ∈ pairs c, w (mask (graphOf c) p)) = ∑ p ∈ pairs c, w (readMask c p) :=
    sum_congr rfl (fun p hp => congrArg w (hs.2.2.2.1 p (mem_powersetCard.mp hp).2).symm)
  rw [show (range (orderOfRow c)).powersetCard 2 = pairs c from rfl, hrew]
  apply sum_by_mask
  intro p hp
  rw [hs.2.2.2.1 p (mem_powersetCard.mp hp).2]
  exact encode_lt _

private def maskCount (c s : ℕ) : ℕ := ((pairs c).filter (fun p => readMask c p = s)).card

private theorem dbRow12_eval (w : ℕ → ℝ) :
    (graphOf dbRow12).card = 4 ∧
    (∑ p ∈ (verts (graphOf dbRow12)).powersetCard 2, w (mask (graphOf dbRow12) p)) =
      4 * w 8 + w 10 + 10 * w 11 := by
  have hc : (graphOf dbRow12).card = 4 := by
    have := (rawOK_sound (c1_all_rawOK dbRow12 dbRow12_mem)).2.2.2
    rw [this]; rfl
  have hm : ∀ s ∈ range 128,
      maskCount dbRow12 s = if s = 8 then 4 else if s = 10 then 1 else if s = 11 then 10 else 0 := by
    decide +kernel
  refine ⟨hc, ?_⟩
  rw [row_local_eq dbRow12 dbRow12_mem w]
  have hsum : (∑ s ∈ range 128, ((maskCount dbRow12 s : ℕ) : ℝ) * w s) =
      ∑ s ∈ range 128, (((if s = 8 then 4 else if s = 10 then 1 else if s = 11 then 10 else 0 : ℕ) : ℝ) * w s) :=
    sum_congr rfl (fun s hs => by rw [hm s hs])
  change (∑ s ∈ range 128, ((maskCount dbRow12 s : ℕ) : ℝ) * w s) = _
  rw [hsum]
  have hsub : ({8, 10, 11} : Finset ℕ) ⊆ range 128 := by decide
  rw [← sum_subset hsub]
  · simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, ↓reduceIte, Nat.cast_ofNat]
    ring
  · intro s _ hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    simp [hnot.1, hnot.2.1, hnot.2.2]

private theorem dbRow754_eval (w : ℕ → ℝ) :
    (graphOf dbRow754).card = 5 ∧
    (∑ p ∈ (verts (graphOf dbRow754)).powersetCard 2, w (mask (graphOf dbRow754) p)) =
      4 * w 16 + 4 * w 20 + w 21 + 12 * w 23 := by
  have hc : (graphOf dbRow754).card = 5 := by
    have := (rawOK_sound (c1_all_rawOK dbRow754 dbRow754_mem)).2.2.2
    rw [this]; rfl
  have hm : ∀ s ∈ range 128,
      maskCount dbRow754 s =
        if s = 16 then 4 else if s = 20 then 4 else if s = 21 then 1 else if s = 23 then 12 else 0 := by
    decide +kernel
  refine ⟨hc, ?_⟩
  rw [row_local_eq dbRow754 dbRow754_mem w]
  have hsum : (∑ s ∈ range 128, ((maskCount dbRow754 s : ℕ) : ℝ) * w s) =
      ∑ s ∈ range 128, (((if s = 16 then 4 else if s = 20 then 4 else if s = 21 then 1 else if s = 23 then 12 else 0 : ℕ) : ℝ) * w s) :=
    sum_congr rfl (fun s hs => by rw [hm s hs])
  change (∑ s ∈ range 128, ((maskCount dbRow754 s : ℕ) : ℝ) * w s) = _
  rw [hsum]
  have hsub : ({16, 20, 21, 23} : Finset ℕ) ⊆ range 128 := by decide
  rw [← sum_subset hsub]
  · simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, ↓reduceIte, Nat.cast_ofNat]
    ring
  · intro s _ hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]

private theorem dbRow854_eval (w : ℕ → ℝ) :
    (graphOf dbRow854).card = 6 ∧
    (∑ p ∈ (verts (graphOf dbRow854)).powersetCard 2, w (mask (graphOf dbRow854) p)) =
      12 * w 40 + w 42 + 15 * w 43 := by
  have hc : (graphOf dbRow854).card = 6 := by
    have := (rawOK_sound (c1_all_rawOK dbRow854 dbRow854_mem)).2.2.2
    rw [this]; rfl
  have hm : ∀ s ∈ range 128,
      maskCount dbRow854 s =
        if s = 40 then 12 else if s = 42 then 1 else if s = 43 then 15 else 0 := by
    decide +kernel
  refine ⟨hc, ?_⟩
  rw [row_local_eq dbRow854 dbRow854_mem w]
  have hsum : (∑ s ∈ range 128, ((maskCount dbRow854 s : ℕ) : ℝ) * w s) =
      ∑ s ∈ range 128, (((if s = 40 then 12 else if s = 42 then 1 else if s = 43 then 15 else 0 : ℕ) : ℝ) * w s) :=
    sum_congr rfl (fun s hs => by rw [hm s hs])
  change (∑ s ∈ range 128, ((maskCount dbRow854 s : ℕ) : ℝ) * w s) = _
  rw [hsum]
  have hsub : ({40, 42, 43} : Finset ℕ) ⊆ range 128 := by decide
  rw [← sum_subset hsub]
  · simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, ↓reduceIte, Nat.cast_ofNat]
    ring
  · intro s _ hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    simp [hnot.1, hnot.2.1, hnot.2.2]

private theorem dbRow1767_eval (w : ℕ → ℝ) :
    (graphOf dbRow1767).card = 7 ∧
    (∑ p ∈ (verts (graphOf dbRow1767)).powersetCard 2, w (mask (graphOf dbRow1767) p)) =
      12 * w 80 + 6 * w 84 + 18 * w 87 := by
  have hc : (graphOf dbRow1767).card = 7 := by
    have := (rawOK_sound (c1_all_rawOK dbRow1767 dbRow1767_mem)).2.2.2
    rw [this]; rfl
  have hm : ∀ s ∈ range 128,
      maskCount dbRow1767 s =
        if s = 80 then 12 else if s = 84 then 6 else if s = 87 then 18 else 0 := by
    decide +kernel
  refine ⟨hc, ?_⟩
  rw [row_local_eq dbRow1767 dbRow1767_mem w]
  have hsum : (∑ s ∈ range 128, ((maskCount dbRow1767 s : ℕ) : ℝ) * w s) =
      ∑ s ∈ range 128, (((if s = 80 then 12 else if s = 84 then 6 else if s = 87 then 18 else 0 : ℕ) : ℝ) * w s) :=
    sum_congr rfl (fun s hs => by rw [hm s hs])
  change (∑ s ∈ range 128, ((maskCount dbRow1767 s : ℕ) : ℝ) * w s) = _
  rw [hsum]
  have hsub : ({80, 84, 87} : Finset ℕ) ⊆ range 128 := by decide
  rw [← sum_subset hsub]
  · simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, ↓reduceIte, Nat.cast_ofNat]
    ring
  · intro s _ hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    simp [hnot.1, hnot.2.1, hnot.2.2]

private theorem pair_singleton_le {w : ℕ → ℝ} (hp : R8PairBound w 1) {s : ℕ} (hs : s < 128) :
    w s ≤ 1 := by
  have h := hp Unit {()} (fun _ => s) (fun _ _ => hs) (by simp) (by
    intro a ha
    have h0 := ha () (mem_singleton_self _)
    have hlt : a () ≤ 7 := by
      unfold picks at h0
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
      rcases h0 with h0 | ⟨h7, _⟩ <;> omega
    simp only [sum_singleton]
    omega)
  simpa using h

private theorem pair_two_le {w : ℕ → ℝ} (hp : R8PairBound w 1) {s t : ℕ}
    (hs : s < 128) (ht : t < 128)
    (hlow : !(low s && low t) = true)
    (havoid : ∀ a b, picks s a = true → picks t b = true → a + b ≠ 8) :
    w s + w t ≤ 1 := by
  have h := hp Bool univ (fun b => if b then s else t)
    (fun b _ => by cases b <;> simp [hs, ht])
    (fun i _ j _ hij => by
      cases i <;> cases j
      · exact (hij rfl).elim
      · simpa [Bool.and_comm] using hlow
      · simpa using hlow
      · exact (hij rfl).elim)
    (fun a ha => by
      have h1 := ha true (mem_univ _)
      have h2 := ha false (mem_univ _)
      simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
      have hsum : (∑ b ∈ (univ : Finset Bool), a b) = a true + a false := by
        simp
      rw [hsum]
      exact havoid _ _ h1 h2)
  simpa using h

private theorem unlimited_zero_of_pair {w : ℕ → ℝ} (hnn : ∀ s < 128, 0 ≤ w s)
    (hp : R8PairBound w 1) {s : ℕ} (hs : s < 128) (hlow : low s = false)
    (hpick : ∀ x, picks s x = true → x = 0 ∨ x = 5 ∨ x = 7) :
    w s = 0 := by
  have hge : 0 ≤ w s := hnn s hs
  by_contra hne
  have hpos : 0 < w s := lt_of_le_of_ne hge (Ne.symm hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / w s)
  have hbound : (k : ℝ) * w s ≤ 1 := by
    have h := hp (Fin k) univ (fun _ => s) (fun _ _ => hs)
      (fun _ _ _ _ _ => by simp [hlow])
      (fun a ha => by
        intro h8
        -- Sum of elements from {0, 5, 7} can never equal 8!
        have hall : ∀ i ∈ (univ : Finset (Fin k)), a i = 0 ∨ a i = 5 ∨ a i = 7 :=
          fun i hi => hpick (a i) (ha i hi)
        have hpos_card : ∃ i ∈ (univ : Finset (Fin k)), a i ≠ 0 := by
          by_contra h0
          push Not at h0
          have : (∑ i ∈ (univ : Finset (Fin k)), a i) = 0 := sum_eq_zero h0
          omega
        obtain ⟨i0, hi0, hne0⟩ := hpos_card
        have h57 : a i0 = 5 ∨ a i0 = 7 := (hall i0 hi0).resolve_left hne0
        have hrem : (∑ j ∈ (univ : Finset (Fin k)).erase i0, a j) + a i0 = 8 := by
          rw [sum_erase_add _ _ hi0]; exact h8
        have hex2 : ∃ j ∈ (univ : Finset (Fin k)).erase i0, a j ≠ 0 := by
          by_contra h0
          push Not at h0
          have : (∑ j ∈ (univ : Finset (Fin k)).erase i0, a j) = 0 := sum_eq_zero h0
          omega
        obtain ⟨j0, hj0, hne1⟩ := hex2
        have hj57 : a j0 = 5 ∨ a j0 = 7 := (hall j0 (mem_of_mem_erase hj0)).resolve_left hne1
        have hle : a j0 ≤ ∑ j ∈ (univ : Finset (Fin k)).erase i0, a j :=
          single_le_sum (fun _ _ => Nat.zero_le _) hj0
        omega)
    simpa [sum_const, nsmul_eq_mul] using h
  have hgt : 1 < (k : ℝ) * w s := by
    have := (div_lt_iff₀ hpos).mp hk
    linarith
  linarith

private theorem picks_16 (x : ℕ) (h : picks 16 x = true) : x = 0 ∨ x = 5 ∨ x = 7 := by
  have hx : x ≤ 7 := by
    unfold picks at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with rfl | ⟨h7, _⟩ <;> omega
  interval_cases x <;> first | (simp_all [picks]; done) | (exfalso; revert h; decide)

private theorem picks_80 (x : ℕ) (h : picks 80 x = true) : x = 0 ∨ x = 5 ∨ x = 7 := by
  have hx : x ≤ 7 := by
    unfold picks at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with rfl | ⟨h7, _⟩ <;> omega
  interval_cases x <;> first | (simp_all [picks]; done) | (exfalso; revert h; decide)

private theorem avoids_pair_dec {s t : ℕ}
    (h : (List.range 8).all (fun a => (List.range 8).all (fun b =>
      !(picks s a && picks t b) || decide (a + b ≠ 8))) = true) :
    ∀ a b, picks s a = true → picks t b = true → a + b ≠ 8 := by
  intro a b ha hb
  have ha7 : a < 8 := by
    unfold picks at ha
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    rcases ha with rfl | ⟨h7, _⟩ <;> omega
  have hb7 : b < 8 := by
    unfold picks at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    rcases hb with rfl | ⟨h7, _⟩ <;> omega
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha7)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb7)
  simpa [ha, hb] using h2

theorem one_weight_lp_dual_barrier_aux (w : ℕ → ℝ) (t : ℝ)
    (hnn : ∀ s < 128, 0 ≤ w s)
    (hloc : ∀ c ∈ C1, LocalBound w t (graphOf c))
    (hp : R8PairBound w 1) :
    5053 * t ≤ 13272 := by
  have hw16 : w 16 = 0 := unlimited_zero_of_pair hnn hp (by decide) (by decide) picks_16
  have hw80 : w 80 = 0 := unlimited_zero_of_pair hnn hp (by decide) (by decide) picks_80
  have hR12 : 4 * t ≤ 4 * w 8 + w 10 + 10 * w 11 := by
    have h := hloc dbRow12 dbRow12_mem
    unfold LocalBound at h
    rw [(dbRow12_eval w).1, (dbRow12_eval w).2] at h
    push_cast at h; linarith
  have hR754 : 5 * t ≤ 4 * w 20 + w 21 + 12 * w 23 := by
    have h := hloc dbRow754 dbRow754_mem
    unfold LocalBound at h
    rw [(dbRow754_eval w).1, (dbRow754_eval w).2, hw16] at h
    push_cast at h; linarith
  have hR854 : 6 * t ≤ 12 * w 40 + w 42 + 15 * w 43 := by
    have h := hloc dbRow854 dbRow854_mem
    unfold LocalBound at h
    rw [(dbRow854_eval w).1, (dbRow854_eval w).2] at h
    push_cast at h; linarith
  have hR1767 : 7 * t ≤ 6 * w 84 + 18 * w 87 := by
    have h := hloc dbRow1767 dbRow1767_mem
    unfold LocalBound at h
    rw [(dbRow1767_eval w).1, (dbRow1767_eval w).2, hw80] at h
    push_cast at h; linarith
  have hP1 : w 23 ≤ 1 := pair_singleton_le hp (by decide)
  have hP2 : w 87 ≤ 1 := pair_singleton_le hp (by decide)
  have hP3 : w 8 + w 23 ≤ 1 := pair_two_le hp (by decide) (by decide) (by decide) (avoids_pair_dec (by decide +kernel))
  have hP4 : w 10 + w 84 ≤ 1 := pair_two_le hp (by decide) (by decide) (by decide) (avoids_pair_dec (by decide +kernel))
  have hP5 : w 11 + w 20 ≤ 1 := pair_two_le hp (by decide) (by decide) (by decide) (avoids_pair_dec (by decide +kernel))
  have hP6 : w 20 + w 43 ≤ 1 := pair_two_le hp (by decide) (by decide) (by decide) (avoids_pair_dec (by decide +kernel))
  have hP7 : w 21 + w 40 ≤ 1 := pair_two_le hp (by decide) (by decide) (by decide) (avoids_pair_dec (by decide +kernel))
  have hP8 : w 42 + w 84 ≤ 1 := pair_two_le hp (by decide) (by decide) (by decide) (avoids_pair_dec (by decide +kernel))
  linarith

end BESPi8
