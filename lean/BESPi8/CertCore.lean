module

public import BESPi8.StructuralLemmas

@[expose] public section

namespace BESPi8
open Finset

-- Byte s, starting at the least significant end, is the numerator for mask s.
def W1 (s : ℕ) : ℕ := (0x901a7890900000909000006d000000009000000d7e0000230000000000000000902400159000001590005412000017004b0000004a0000038b000000000000009090901090000010901850100000000090284c107e7e7e1800000000000000009066820f9000000f900f781200000000906090009060000090489000817b8000 >>> (8*s)) % 256
def W2 (s : ℕ) : ℕ := (0x90007890900000909000006d000000009000000d7e0000230000000000000000010000000000000000000000000017004b0000004a0000038b00000000000000903a9010900000109000000a000000000000000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (8*s)) % 256

def reach (l : List ℕ) : ℕ → Bool :=
  l.foldr (fun s (f : ℕ → Bool) t => (List.range 8).any fun j =>
    decide (j ≤ t) && picks (s % 128) j && f (t-j)) (fun t => t == 0)

theorem reach_cons (s : ℕ) (l : List ℕ) (t : ℕ) :
    reach (s :: l) t = (List.range 8).any (fun j =>
      decide (j ≤ t) && picks (s % 128) j && reach l (t-j)) := rfl

def unlimited (s : ℕ) : Bool := !low s && !reach (List.replicate 8 s) 8

def Bounds (w₁ w₂ : ℕ → ℕ) (D : ℕ) :=
  (w₁ 0 = 0 ∧ w₂ 0 = 0) ∧
  ∀ s < 128, (0 ≤ w₂ s ∧ w₂ s ≤ w₁ s ∧ w₁ s ≤ D) ∧
    (unlimited s = true → w₁ s = 0 ∧ w₂ s = 0)

set_option maxHeartbeats 0 in
theorem bounds_aux : Bounds W1 W2 144 ∧ ((List.range 128).filter unlimited).length = 12 := by
  have h : (List.range 128).all (fun s => decide (W2 s ≤ W1 s ∧ W1 s ≤ 144) &&
      (!unlimited s || decide (W1 s = 0 ∧ W2 s = 0))) = true := by decide +kernel
  refine ⟨⟨by decide, fun s hs => ?_⟩, by decide +kernel⟩
  have ht := List.all_eq_true.mp h s (List.mem_range.mpr hs)
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ht
  refine ⟨⟨Nat.zero_le _,of_decide_eq_true h₁⟩,fun hu => ?_⟩
  simpa only [hu, Bool.not_true, Bool.false_or, decide_eq_true_eq] using h₂

def positive : List ℕ := (List.range 256).filter fun s => decide (0 < pay W1 W2 s)

def nextMasks (l : List ℕ) : List ℕ :=
  positive.filter fun s => (l.all fun x => decide (x ≤ s) && compatible s x) &&
    !reach (s :: l) 8

def dfs : ℕ → List ℕ → List (List ℕ)
  | 0, l => [l]
  | k+1, l => l :: (nextMasks l).flatMap (fun s => dfs k (s :: l))

def cost (l : List ℕ) := (l.map (pay W1 W2)).sum

-- A boundary node is accepted only if it has no admissible continuation.
def checkedTree : ℕ → List ℕ → Bool
  | 0, l => decide (cost l ≤ 144) && (nextMasks l).isEmpty
  | k+1, l => decide (cost l ≤ 144) && (nextMasks l).all (fun s => checkedTree k (s :: l))

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem pair_computation :
    checkedTree 3 [] = true ∧ (dfs 3 []).length = 176 ∧
    ((dfs 3 []).map cost).max? = some 144 := by decide +kernel

theorem tree_root {k : ℕ} {l : List ℕ} (ht : checkedTree k l = true) :
    cost l ≤ 144 := by
  cases k <;> rw [checkedTree,Bool.and_eq_true] at ht <;> exact of_decide_eq_true ht.1

theorem tree_step {k x : ℕ} {l : List ℕ} (ht : checkedTree k l = true)
    (hx : x ∈ nextMasks l) : ∃ j < k, checkedTree j (x :: l) = true := by
  cases k with
  | zero =>
    rw [checkedTree,Bool.and_eq_true] at ht
    rw [List.isEmpty_iff.mp ht.2] at hx
    contradiction
  | succ k =>
    rw [checkedTree,Bool.and_eq_true] at ht
    exact ⟨k,Nat.lt_succ_self _,List.all_eq_true.mp ht.2 x hx⟩

theorem tree_sound (fuel : ℕ) (l : List ℕ) (ht : checkedTree fuel l = true)
    {ι : Type} [DecidableEq ι] (I : Finset ι) (s : ι → ℕ)
    (hs : ∀ i ∈ I, s i < 256)
    (hw : ∀ i ∈ I, 0 < pay W1 W2 (s i))
    (hc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → compatible (s i) (s j) = true)
    (hl : ∀ i ∈ I, ∀ x ∈ l, x ≤ s i ∧ compatible (s i) x = true)
    (ha : ∀ a : ι → ℕ, (∀ i ∈ I, picks (s i % 128) (a i) = true) →
      ∀ r, reach l r = true → r + ∑ i ∈ I, a i ≠ 8) :
    cost l + ∑ i ∈ I, pay W1 W2 (s i) ≤ 144 := by
  induction fuel using Nat.strong_induction_on generalizing l I with
  | _ k ih =>
    rcases I.eq_empty_or_nonempty with hI | hI
    · rw [hI, sum_empty, Nat.add_zero]
      exact tree_root ht
    obtain ⟨i,hi,hmin⟩ := I.exists_min_image s hI
    let J := I.erase i
    have hj : J ⊆ I := erase_subset _ _
    have ha' : ∀ a : ι → ℕ, (∀ j ∈ J, picks (s j % 128) (a j) = true) →
        ∀ r, reach (s i :: l) r = true → r + ∑ j ∈ J, a j ≠ 8 := by
      intro a hpa r hr
      rw [reach_cons, List.any_eq_true] at hr
      obtain ⟨d,_,hd⟩ := hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      let b := fun j => if j = i then d else a j
      have hb : ∀ j ∈ I, picks (s j % 128) (b j) = true := by
        intro j hj'
        by_cases h : j = i
        · subst j
          rw [show b i = d by simp [b]]
          exact hd.1.2
        · rw [show b j = a j from ite_eq_right h]
          exact hpa j (mem_erase.mpr ⟨h,hj'⟩)
      have hsum : (∑ j ∈ I, b j) = (∑ j ∈ J, a j) + d := by
        rw [← sum_erase_add I b hi]
        have he : (∑ j ∈ J, b j) = ∑ j ∈ J, a j :=
          sum_congr rfl (fun j h => ite_eq_right (mem_erase.mp h).1)
        change (∑ j ∈ J, b j) + b i = _
        rw [he, show b i = d by simp [b]]
      have h := ha b hb (r-d) hd.2
      rw [hsum] at h
      omega
    have hn : s i ∈ nextMasks l := by
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hs i hi),
        decide_eq_true (hw i hi)⟩, Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · exact List.all_eq_true.mpr fun x hx => Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (hl i hi x hx).1, (hl i hi x hx).2⟩
      · cases he : reach (s i :: l) 8 with
        | false => rfl
        | true =>
          have h := ha' (fun _ => 0) (by simp [picks]) 8 he
          exact (h (by simp)).elim
    obtain ⟨t,hlt,hchild⟩ := tree_step ht hn
    have hc' : ∀ j ∈ J, ∀ x ∈ s i :: l, x ≤ s j ∧ compatible (s j) x = true := by
      intro j hj' x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ⟨hmin j (hj hj'),hc j (hj hj') i hi (mem_erase.mp hj').1⟩
      · exact hl j (hj hj') x h
    have h := ih t hlt (s i :: l) hchild J
      (fun j h => hs j (hj h)) (fun j h => hw j (hj h))
      (fun j h u hu => hc j (hj h) u (hj hu)) hc' ha'
    rw [← sum_erase_add I (fun j => pay W1 W2 (s j)) hi]
    change cost l + ((∑ j ∈ J, pay W1 W2 (s j)) + pay W1 W2 (s i)) ≤ 144
    rw [show cost (s i :: l) = pay W1 W2 (s i) + cost l by simp [cost]] at h
    omega

theorem pair_aux : PairBound W1 W2 144 := by
  classical
  intro ι I s hs hc ha
  let J := I.filter fun i => 0 < pay W1 W2 (s i)
  have hj : J ⊆ I := filter_subset _ _
  have hz : ∀ i ∈ I, i ∉ J → pay W1 W2 (s i) = 0 := by
    intro i hi h
    exact Nat.eq_zero_of_not_pos (fun hp => h (mem_filter.mpr ⟨hi,hp⟩))
  rw [← sum_subset hj hz]
  have h := tree_sound 3 [] pair_computation.1 J s (fun i hi => hs i (hj hi))
    (fun _ hi => (mem_filter.mp hi).2)
    (fun i hi j h => hc i (hj hi) j (hj h)) (by simp) (by
      intro a hpa r hr
      have hr' : r = 0 := by simpa [reach] using hr
      let b := fun i => if i ∈ J then a i else 0
      have hb : ∀ i ∈ I, picks (s i % 128) (b i) = true := by
        intro i _
        by_cases hi : i ∈ J
        · rw [show b i = a i from ite_eq_left hi]
          exact hpa i hi
        · simp [b,hi,picks]
      have he : (∑ i ∈ J, a i) = ∑ i ∈ I, b i := by
        rw [← sum_subset hj (show ∀ i ∈ I, i ∉ J → b i = 0 from
          fun _ _ h => ite_eq_right h)]
        exact sum_congr rfl (fun _ h => (ite_eq_left h).symm)
      rw [hr', zero_add, he]
      exact ha b hb)
  exact le_trans (Nat.le_add_left _ _) h

end BESPi8
