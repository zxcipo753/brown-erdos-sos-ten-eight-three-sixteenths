module

public import LiebGap2.Main

@[expose] public section

open scoped Classical Matrix ComplexOrder

namespace LiebGap2.Audit

theorem spec_gate_dominance_hierarchy :
    SpecGate.dominance_hierarchy =
    (
      let traceTest {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :=
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : Representation ℂ H V), Representation.IsIrreducible ρ →
          ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
            ((Module.finrank ℂ V : ℂ)⁻¹ * ∑ g : H, ρ.character g * ∏ i : Fin n, A i (g.1 i)).re ≤
              A.permanent.re
      let vectorTest {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :=
        ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        ∀ (f : ℕ) (R : H →* Matrix (Fin f) (Fin f) ℂ), (∀ g, (R g)ᴴ * R g = 1) →
        ∀ x : Fin f → ℂ, (star x ⬝ᵥ ((∑ g : H, (∏ i : Fin n, A i (g.1 i)) • R g) *ᵥ x)).re ≤
          A.permanent.re * ∑ i, ‖x i‖ ^ 2
      ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))),
        ((∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
          (∑ g : H, ‖∏ i : Fin n, A i (g.1 i)‖) ≤ A.permanent.re) → vectorTest H) ∧
        (vectorTest H → traceTest H) ∧
        (∀ K : Subgroup (Equiv.Perm (Fin n)), K ≤ H → vectorTest H → vectorTest K) ∧
        ∀ σ : Equiv.Perm (Fin n),
          (traceTest H → traceTest (H.map (MulAut.conj σ).toMonoidHom)) ∧
          (vectorTest H → vectorTest (H.map (MulAut.conj σ).toMonoidHom))) := rfl

theorem spec_gate_clifford_coset_averaging :
    SpecGate.clifford_coset_averaging =
    (
      let traceTest {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :=
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : Representation ℂ H V), Representation.IsIrreducible ρ →
          ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
            ((Module.finrank ℂ V : ℂ)⁻¹ * ∑ g : H, ρ.character g * ∏ i : Fin n, A i (g.1 i)).re ≤
              A.permanent.re
      ∀ (n : ℕ) (J K : Subgroup (Equiv.Perm (Fin n))) (_h : J ≤ K)
        (r : (K ⧸ J.subgroupOf K) → K), (∀ i, (QuotientGroup.mk (r i) : K ⧸ J.subgroupOf K) = i) →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ J V),
        let B := fun i => A.submatrix (r i).1 (r i).1
        let χ := fun x : K => ∑ i, ∑ y : J,
          if (r i).1 * y.1 * (r i).1⁻¹ = x.1 then ρ.character y else 0
        let c := (Fintype.card (K ⧸ J.subgroupOf K) : ℂ)⁻¹
        let z := c * ((Module.finrank ℂ V : ℂ)⁻¹ * ∑ x : K, χ x * (∏ i, A i (x.1 i)))
        (∀ i, (B i).PosSemidef ∧ (B i).permanent = A.permanent) ∧
          z = c * ∑ i, ((Module.finrank ℂ V : ℂ)⁻¹ * ∑ y : J, ρ.character y * ∏ j, B i j (y.1 j)) ∧
          (traceTest J → z.re ≤ A.permanent.re)) := rfl

theorem spec_gate_fourier_matrix_positivity :
    SpecGate.fourier_matrix_positivity =
    (
      ∀ (n m d f : ℕ) (H : Subgroup (Equiv.Perm (Fin n)))
        (R : H →* Matrix (Fin f) (Fin f) ℂ), (∀ g, (R g)ᴴ * R g = 1) →
      ∀ X : Fin m → Matrix (Fin d) (Fin n) ℂ,
        let K := fun i j => ∑ g : H, (∏ r, ((X i)ᴴ * X j) r (g.1 r)) • R g
        Matrix.PosSemidef (fun u v : Fin m × Fin f => K u.1 v.1 v.2 u.2) ∧
        (∀ i, (K i i).PosSemidef) ∧
        ∀ i j, (∑ a, ∑ b, ‖K i j a b‖ ^ 2) ≤ (K i i).trace.re * (K j j).trace.re) := rfl

theorem spec_gate_removing_invariant_set :
    SpecGate.removing_invariant_set =
    (
      let traceTest {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :=
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : Representation ℂ H V), Representation.IsIrreducible ρ →
          ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
            ((Module.finrank ℂ V : ℂ)⁻¹ * ∑ g : H, ρ.character g * ∏ i : Fin n, A i (g.1 i)).re ≤
              A.permanent.re
      let vectorTest {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :=
        ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        ∀ (f : ℕ) (R : H →* Matrix (Fin f) (Fin f) ℂ), (∀ g, (R g)ᴴ * R g = 1) →
        ∀ x : Fin f → ℂ, (star x ⬝ᵥ ((∑ g : H, (∏ i : Fin n, A i (g.1 i)) • R g) *ᵥ x)).re ≤
          A.permanent.re * ∑ i, ‖x i‖ ^ 2
      ∀ (m k : ℕ) (G : Subgroup (Equiv.Perm (Fin (m + k)))),
        let e : Fin m ⊕ Fin k ≃ Fin (m+k) := finSumFinEquiv
        ((∀ g : G, ∀ i, ∃ j, e (Sum.inl j) = g.1 (e (Sum.inl i))) →
         (∀ g : G, ∀ i, ∃ j, e (Sum.inr j) = g.1 (e (Sum.inr i))) →
         ∃ (p : G →* Equiv.Perm (Fin m)) (s : G →* Equiv.Perm (Fin k)),
           (∀ g : G, ∀ i, g.1 (e (Sum.inl i)) = e (Sum.inl (p g i))) ∧
           (∀ g : G, ∀ j, g.1 (e (Sum.inr j)) = e (Sum.inr (s g j)))) ∧
        ∀ (p : G →* Equiv.Perm (Fin m)) (s : G →* Equiv.Perm (Fin k)),
        (∀ g : G, ∀ i, g.1 (e (Sum.inl i)) = e (Sum.inl (p g i))) →
        (∀ g : G, ∀ j, g.1 (e (Sum.inr j)) = e (Sum.inr (s g j))) →
        let U := p.range
        let V := (s.comp p.ker.subtype).range
        (vectorTest U → traceTest V → traceTest G) ∧
        (vectorTest U → vectorTest V → vectorTest G)) := rfl

theorem spec_gate_binary_parity_orthogonality :
    SpecGate.binary_parity_orthogonality =
    (
      ∀ (m : ℕ) (C : Submodule (ZMod 2) (Fin m → ZMod 2)) (v α s : Fin m → ZMod 2),
        let D := {ε : Fin m → ZMod 2 // ∀ c ∈ C, (∑ i, ε i * c i) = 0}
        let χ := fun u : Fin m → ZMod 2 => (-1 : ℝ) ^ (∑ i, u i * (s i - v i)).val
        (if s - v ∈ C then χ α else 0) =
          (Fintype.card D : ℝ)⁻¹ * ∑ ε : D, χ (α + ε.1)) := rfl

theorem spec_gate_alternating_submodule_dichotomy :
    SpecGate.alternating_submodule_dichotomy =
    (
      ∀ m : ℕ, 5 ≤ m →
        (∀ C : Submodule (ZMod 2) (Fin m → ZMod 2),
          (∀ g : alternatingGroup (Fin m), ∀ v ∈ C, v ∘ g.1 ∈ C) →
          (∀ v ∈ C, ∀ i j, v i = v j) ∨ (∀ w, (∑ i, w i) = 0 → w ∈ C)) ∧
        (∀ φ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2,
          (∀ g : alternatingGroup (Fin m), ∀ w, (∑ i, w i) = 0 → φ (w ∘ g.1) = φ w) →
          ∀ w, (∑ i, w i) = 0 → φ w = 0)) := rfl

theorem spec_gate_parity_class_power_mean :
    SpecGate.parity_class_power_mean =
    (
      ∀ m : ℕ, 2 ≤ m →
        let p := (m : ℝ) / ((m : ℝ) - 1)
        (∀ (b : ZMod 2) (f : Fin m → ZMod 2 → ℝ), (∀ i x, 0 ≤ f i x) →
          ((∑ ε : {w : Fin m → ZMod 2 // (∑ i, w i) = b}, ∏ i, f i (ε.1 i)) /
            (2 : ℝ) ^ (m-1)) ^ m ≤
          ∏ i, ((f i 0 ^ p + f i 1 ^ p) / 2) ^ (m-1)) ∧
        (5 ≤ m → p ≤ 5 / 4 ∧ (5 / 4 : ℝ) < 3 / 2 ∧
          ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
            ((a ^ p + b ^ p) / 2) ^ (1 / p) ≤
            ((a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ)) ∧
        (∀ q : ℝ, 0 < q → q < p → (2 : ℝ) ^ (-(m : ℝ) / q) < 2 ^ (1 - (m : ℝ)))) := rfl

theorem spec_gate_giant_kernel_structural_theorems :
    SpecGate.giant_kernel_structural_theorems =
    (
      ∀ a : ℕ, 5 ≤ a →
        (∀ σ : Equiv.Perm (Fin a), (∀ g : alternatingGroup (Fin a), σ * g.1 = g.1 * σ) → σ = 1) ∧
        (∀ (L : Subgroup (Equiv.Perm (Fin a))) (h : alternatingGroup (Fin a) ≤ L)
          (N : Subgroup L), N.Normal → N = ⊥ ∨ ∀ g : alternatingGroup (Fin a), Subgroup.inclusion h g ∈ N) ∧
        (∀ h : ℕ, 4 ≤ h → 4 * (a + h - 4) ≤ a * h) ∧
        (∀ h : ℕ, h = 2 ∨ h = 3 → 2 * (a - 1) ≤ a * h) ∧
        (∀ b : ℕ, 2 ≤ b → 99 * (b - 1) ≤ 25 * (a * b))) := rfl

theorem spec_gate_nonsplit_base_capacity_transfer :
    SpecGate.nonsplit_base_capacity_transfer =
    (
      (∀ (b : ℕ) (T : Subgroup (Equiv.Perm (Fin b))) (q : ℝ), 1 ≤ q →
        let base := fun B : Finset (Fin b) => ∀ g h : T, (∀ i ∈ B, g.1 i = h.1 i) → g = h
        let law := fun μ : Finset (Fin b) → ℝ =>
          (∀ B, 0 ≤ μ B) ∧ (∑ B, μ B) = 1 ∧ (∀ B, 0 < μ B → base B) ∧
          ∀ i, (∑ B, if i ∈ B then μ B else 0) = 1 / q
        (∀ (W : Matrix (Fin b) (Fin b) ℝ) (x : Fin b → ℝ) (μ : Finset (Fin b) → ℝ),
          (∀ i j, 0 ≤ W i j) → (∀ i, 0 < x i) → law μ →
          (∑ g : T, ∏ i, W i (g.1 i)) ≤ (∏ i, (∑ j, W i j ^ q * x j) / x i) ^ (1 / q)) ∧
        ((∀ i j, ∃ g : T, g.1 i = j) → ∀ B : Finset (Fin b), base B → q * B.card = (b : ℝ) →
          law (fun S => ∑ g : T, if B.image g.1 = S then (Fintype.card T : ℝ)⁻¹ else 0))) ∧
      (∀ (d : ℕ) (X Y : Matrix (Fin d) (Fin 2) ℂ),
        let C := Xᴴ * Y
        ‖C 0 0 * C 1 1‖ + ‖C 0 1 * C 1 0‖ ≤
          Real.sqrt ((Xᴴ * X).permanent.re * (Yᴴ * Y).permanent.re)) ∧
      (∀ (d : ℕ) (X Y : Matrix (Fin d) (Fin 2) ℂ) (U V : Matrix (Fin d) (Fin d) ℂ), Uᴴ * V = 1 →
        ‖(Xᴴ * Y) 0 0 * (Xᴴ * Y) 1 1‖ + ‖(Xᴴ * Y) 0 1 * (Xᴴ * Y) 1 0‖ ≤
          Real.sqrt (((U*X)ᴴ * (U*X)).permanent.re * ((V*Y)ᴴ * (V*Y)).permanent.re))) := rfl

theorem spec_gate_split_support_holder :
    SpecGate.split_support_holder =
    (
      ∀ (b : ℕ) (q₁ q₂ : ℝ), 1 ≤ q₁ → 1 ≤ q₂ → 1 ≤ 1/q₁ + 1/q₂ →
      ∀ (W U V : Matrix (Fin b) (Fin b) ℝ) (P Q : ℝ), 0 ≤ P → 0 ≤ Q →
        (∀ i j, 0 ≤ W i j ∧ 0 ≤ U i j ∧ 0 ≤ V i j ∧ W i j ≤ U i j * V i j) →
        Matrix.permanent (fun i j => U i j ^ q₁) ≤ P ^ q₁ →
        Matrix.permanent (fun i j => V i j ^ q₂) ≤ Q ^ q₂ →
        W.permanent ≤ P * Q) := rfl

theorem spec_gate_cubic_operator_bounds :
    SpecGate.cubic_operator_bounds =
    (
      (∀ C : Matrix (Fin 3) (Fin 3) ℂ,
        let E := fun A : Matrix (Fin 3) (Fin 3) ℂ =>
          ∑ g : alternatingGroup (Fin 3), ∏ i, A i (g.1 i)
        let O := fun A : Matrix (Fin 3) (Fin 3) ℂ =>
          ∑ g ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = -1),
            ∏ i, A i (g i)
        let B : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (‖C i j‖ : ℂ)
        ‖E C‖ ^ 2 + ‖O C‖ ^ 2 = (‖C.permanent‖ ^ 2 + ‖C.det‖ ^ 2) / 2 ∧
        (E B).re ^ 2 + (O B).re ^ 2 ≤ ∏ r, ∑ s, ‖C r s‖ ^ 2) ∧
      (∀ d s : ℝ, 0 ≤ d → d ≤ 1 → 3*d^2 ≤ s →
        (1+2*d^3)^2 + s^2 - 9*d^4 ≤ (1 + (1/2) * max (s-2*d^3) (2*s-1))^2) ∧
      (let d : ℝ := 2
       let s : ℝ := 12
       0 ≤ d ∧ 3*d^2 ≤ s ∧ (1 + (1/2) * max (s-2*d^3) (2*s-1))^2 < (1+2*d^3)^2 + s^2 - 9*d^4)) := rfl

theorem spec_gate_binary_inner_wreaths_a16_a18 :
    SpecGate.binary_inner_wreaths_a16_a18 =
    (
      (∀ (m : ℕ) (v : ℝ), 0 ≤ v → ∀ b : Fin (m+1) → ℝ, (∀ h, 0 ≤ b h) →
        let N := ∑ h : Fin (m+1), (1 + (h.val : ℝ)) * b h
        let P := ∑ h : Fin (m+1), (1 + v) ^ h.val * b h
        v * N + (1-v) * ∑ h, b h ≤ P ∧
        ∀ α d : ℝ, α ≤ 1 → d ≤ b 0 →
          (∀ h : Fin (m+1), α * (1 + (h.val : ℝ)) ≤ (1+v)^h.val) → α*N + (1-α)*d ≤ P) ∧
      (∀ h : Fin 8, (137641/187500 : ℝ) * (1 + (h.val : ℝ)) ≤ (1+484/1000)^h.val) ∧
      (∀ h : Fin 9, (82369/120000 : ℝ) * (1 + (h.val : ℝ)) ≤ (1+435/1000)^h.val) ∧
      ((1+484/1000 : ℚ)^2 / 3 = 137641/187500 ∧ (1+435/1000 : ℚ)^2 / 3 = 82369/120000 ∧
       (137641/187500 : ℚ) * (82369/120000) = 11337351529/22500000000 ∧
       (1/2 : ℚ) < 11337351529/22500000000) ∧
      (let test := fun (m : ℕ) (x y v : ℝ) =>
        let w := fun a : ℝ => (∑ j ∈ Finset.range m, (1 + 4*(m : ℝ)*a) ^ ((j : ℝ) / m)) / (4*(m : ℝ))
        w x + w y ≤ 1/v
       test 7 (1/2) (1/2) (47/100) ∧ test 7 (49/218) (169/218) (484/1000) ∧
       test 8 (1/2) (1/2) (42/100) ∧ test 8 (49/218) (169/218) (435/1000)) ∧
      (∀ (d : ℕ) (x y z : Fin d → ℂ),
        (∑ i, ‖x i‖^2) = 1 → (∑ i, ‖y i‖^2) = 1 → (∑ i, ‖z i‖^2) = 1 →
        let p := ‖star x ⬝ᵥ y‖ ^ 2
        let q := ‖star y ⬝ᵥ z‖ ^ 2
        4*p*q ≤ (p+q)^2 ∧ (p+q)^2 ≤ p+q+2*((star x ⬝ᵥ y)*(star y ⬝ᵥ z)*(star z ⬝ᵥ x)).re) ∧
      (Nat.factorial 8 ^ 2 ≤ 170^2 * 90^2 * 7 ∧ Nat.factorial 8 ^ 2 ≤ 248^2 * 42^2 * 15 ∧
       Nat.factorial 9 ^ 2 ≤ 1728^2 * 70^2 * 9 ∧ Nat.factorial 9 ^ 2 ≤ 2232^2 * 42^2 * 15) ∧
      (∀ x y z δ : ℝ, ∀ s : ℝ, s = 1 ∨ s = -1 →
        0 ≤ 168/(3-1)*x + 42/(0-1)*(y+s*δ) + 168/(-3-1)*z → y+s*δ ≤ 2*x-z) ∧
      (∀ n : ℕ, n = 7 ∨ n = 8 →
        let row := fun (L : Subgroup (Equiv.Perm (Fin (n+1)))) (c e : ZMod 2) (N : ℕ) =>
          ∃ G : Subgroup (Equiv.Perm (Fin (n+1) × ZMod 2)), Fintype.card G = N ∧
            ∀ g, g ∈ G ↔ ∃ (σ : L) (v : Fin (n+1) → ZMod 2),
              c * (∑ i, v i) = e * (if Equiv.Perm.sign σ.1 = 1 then 0 else 1) ∧
              ∀ i x, g (i,x) = (σ.1 i, x + v i)
        let f := Nat.factorial (n+1)
        row (alternatingGroup _) 0 0 (2^(n+1)*(f/2)) ∧ row (alternatingGroup _) 1 0 (2^n*(f/2)) ∧
        row ⊤ 1 1 (2^n*f) ∧ row ⊤ 1 0 (2^n*f) ∧ row ⊤ 0 0 (2^(n+1)*f)) ∧
      ((∀ R : ℝ, ((2*R-1)+1)/2 = R) ∧
        let images := ([8,9] : List ℕ).flatMap fun t => (List.range 5).map fun i => (t,i)
        let settled := fun v : ℕ × ℕ => decide (v.2 < 2 ∨ (v.1 = 8 ∧ v.2 = 2))
        images.filter settled = [(8,0),(8,1),(8,2),(9,0),(9,1)] ∧
        images.filter (fun v => !(settled v)) = [(8,3),(8,4),(9,2),(9,3),(9,4)]) ∧
      (let signed := fun n : ℕ => ∀ A : Matrix (Fin (n*2)) (Fin (n*2)) ℂ, A.PosSemidef →
         (Matrix.permanent (fun i j : Fin n => Matrix.permanent (fun r s : Fin 2 =>
           A (finProdFinEquiv (i,r)) (finProdFinEquiv (j,s))))).re ≤ A.permanent.re
       signed 9 → signed 8)) := rfl

theorem spec_gate_dihedral_nine_spaces_and_a4_rigidity :
    SpecGate.dihedral_nine_spaces_and_a4_rigidity =
    (
      (∀ (m : ℕ), 5 ≤ m →
        ∀ M : Submodule (ZMod 2) ((Fin m → ZMod 2) × (Fin m → ZMod 2)),
          (∀ x q, (x,q) ∈ M → ∀ e : Fin m → ZMod 2, (∑ i, e i) = 0 → (x + e*q,q) ∈ M) →
          (∀ x q, (x,q) ∈ M → ∀ g : alternatingGroup (Fin m), (x ∘ g.1,q ∘ g.1) ∈ M) →
          let R := fun x : Fin m → ZMod 2 => x = 0 ∨ x = 1
          let E := fun x : Fin m → ZMod 2 => (∑ i, x i) = 0
          ∃! j : Fin 9, ∀ x q, (x,q) ∈ M ↔
            ![q = 0 ∧ x = 0, q = 0 ∧ R x, q = 0 ∧ E x, q = 0,
              R q, R q ∧ E x, (q = 0 ∧ E x) ∨ (q = 1 ∧ (∑ i, x i) = 1), E q,
              (x,q) ∈ (⊤ : Submodule (ZMod 2) ((Fin m → ZMod 2) × (Fin m → ZMod 2)))] j) ∧
      (∀ (m : ℕ), 6 ≤ m → ∀ P : ℝ, 1 ≤ P →
        (((P+1)/2)^m + ((P-1)/2)^m) ^ (1/(m : ℝ)) ≤ 1 + 2 ^ (1/(m : ℝ)-1) * (P-1)) ∧
      ((2 : ℝ) ^ (1/(6 : ℝ)-1) < 18/25) ∧
      (∀ S D R : ℝ,
        ((∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧ S = (2+t^2)/3 ∧
          R ≥ S-2+((4+t)/3)^2*(2-(4+t)/3) ∧
          ((t ≤ 1 ∧ 0 ≤ D) ∨ (1 ≤ t ∧ S-1-2*R-S^2/6 ≤ D))) ∨
          (2 ≤ S ∧ S ≤ 6 ∧ S-2 ≤ R ∧ S-1-2*R-S^2/6 ≤ D)) →
        0 < 1+D+5*R-Real.sqrt (S*(S^2/3-2*D+2*S-2-4*R)/3) ∨
          (S = 2 ∧ R = 0 ∧ 4-2*S+2*R = 0)) ∧
      (∀ a b c d e : ℝ, 457/1000 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ e →
        51/49 ≤ 2*a*e + 2*b*d + c^2)) := rfl

theorem spec_gate_exact_witnesses_and_tetrahedron :
    SpecGate.exact_witnesses_and_tetrahedron =
    (
      (let u := Complex.I * (Real.sqrt 3 : ℂ)
       let K : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,1,-1; -1,0,1,1; -1,-1,0,-1; 1,-1,1,0]
       let G := (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + u • K
       let V : Finset (Equiv.Perm (Fin 4)) := {1, Equiv.swap 0 1 * Equiv.swap 2 3,
          Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}
       let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
       let s := fun h : Equiv.Perm (Fin 4) => ∑ t ∈ V, ∏ i, G i ((h*t) i)
       let ω := (-1+u)/2
       let f := fun j : ℕ => s 1 + ω^j * s g + ω^(2*j) * s g⁻¹
       G.IsHermitian ∧ G*G = (6 : ℂ) • G ∧ G.PosSemidef ∧ G.det = 0 ∧ G.permanent = 216 ∧
       s 1 = 108 ∧ s g = 36*u ∧ s g⁻¹ = -36*u ∧ f 0 = 108 ∧ f 1 = 0 ∧ f 2 = 216) ∧
      (let X : Matrix (Fin 2) (Fin 4) ℂ := !![1,1,1,1; 0,0,1,Complex.I]
       let A := Xᴴ * X
       let r := finRotate 4
       let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3
       let a := fun j : ℕ => ∏ i, A i ((r^j) i)
       let F := fun l : ℕ => ∑ j : Fin 4, Complex.I ^ (l*j.val) * a j.val
       A.PosSemidef ∧ r^4 = 1 ∧ s^2 = 1 ∧ s*r*s = r^3 ∧
       a 0 = 4 ∧ a 1 = 1+Complex.I ∧ a 2 = 1 ∧ a 3 = 1-Complex.I ∧
       F 0 = 7 ∧ F 1 = 1 ∧ F 2 = 3 ∧ F 3 = 5 ∧ (F 1 + F 3)/2 = 3 ∧
       ((F 1 + F 3)/2).re < (F 3).re) ∧
      (let X : Matrix (Fin 2) (Fin 4) ℂ := !![1,0,1,1; 0,1,1,-1]
       let A := Xᴴ * X
       let B := A.submatrix (Fin.castAdd 2 : Fin 2 → Fin 4) (Fin.natAdd 2 : Fin 2 → Fin 4)
       A.PosSemidef ∧ B.permanent = 0 ∧ B.det = -2 ∧ A.permanent = 12 ∧ ‖B.permanent‖ < ‖B.det‖) ∧
      (let A := (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.of (fun _ _ => (1 : ℂ))
       let B : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (‖A i j‖ : ℂ)
       A.PosSemidef ∧ A.permanent = 12 ∧ B.permanent = 16 ∧ A.permanent.re < B.permanent.re)) := rfl

theorem spec_gate_finite_catalogue_and_certificates :
    SpecGate.finite_catalogue_and_certificates =
    (
      (([3,2,5,5,9,7,6,4,7,2,4,20,8,2,6] : List ℕ).sum = 90 ∧
        let degrees := (List.range 15).map (· + 5)
        let cells := fun a : ℕ => (List.range a).filter fun c => decide (2 ≤ c ∧ a % c = 0)
        let special := fun a : ℕ => (cells a).filter fun c =>
          decide ((c = 2 ∧ 6 ≤ a/c) ∨ (c = 3 ∧ 5 ≤ a/c))
        degrees.map cells =
          [[],[2,3],[],[2,4],[3],[2,5],[],[2,3,4,6],[],[2,7],[3,5],[2,4,8],[],[2,3,6,9],[]] ∧
        degrees.filter (fun a => (special a).isEmpty) = [5,6,7,8,9,10,11,13,17,19] ∧
        (degrees.flatMap fun a => (special a).map fun c => (a,c,a/c)) =
          [(12,2,6),(14,2,7),(15,3,5),(16,2,8),(18,2,9),(18,3,6)]) ∧
      (([2,4,6,9,13,19,26,36] : List ℕ).sum = 115 ∧
       ([48,65,85,112,145,189,241] : List ℕ).sum = 885 ∧
       ([1,1,2,2,2,2,3,3,3,4,5,5,5,6] : List ℕ).sum = 44) ∧
      (let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
          (13,1,1,17,7132769280000,2357947691,12),
          (13,2,2,15,44154880,255879,65),
          (13,3,45,13,5346000,218491,208),
          (14,1,1,17,25939375,1872,13),
          (14,2,2,14,114633792,171875,77),
          (14,3,62,13,259875,3328,273),
          (15,1,1,17,122915642572800000,1792160394037,14),
          (15,2,2,17,6657251328000,2357947691,90),
          (15,3,82,14,16400384,59049,350),
          (16,1,1,23,103039402752000,282475249,15),
          (16,2,2,18,129696875,9984,104),
          (16,3,109,14,936175968,859375,440),
          (17,1,1,20,109401451134976,52734375,16),
          (17,2,2,17,1966650281164800000,30466726698629,119),
          (17,3,142,14,187235193600000,40085110747,544),
          (18,1,1,24,3669288223866890625,292057776128,17),
          (18,2,2,18,97314991488000,282475249,135),
          (18,3,186,15,129696875,5967,663),
          (19,1,1,23,231041655479180722176000000,2862423051509815793,18),
          (19,2,2,21,218802902269952,111328125,152),
          (19,3,238,15,3714783864422400000,34051047486703,798)]
       rows.length = 21 ∧ (rows.map (fun x => x.2.2.1)).sum = 885 ∧
       (rows.map (fun x => x.2.2.2.1)).sum = 359 ∧
       (rows.all fun (n,k,count,r,a,b,d) =>
          let t := n-2*k
          let u := 32*n
          let f := n*(n-3)/2
          let B := n*(n-1)/2
          let D := (n-2)*(n-3)/2
          let p := if n = 13 then 3 else 2
          let q := if n = 13 then 4 else 3
          decide (13 ≤ n ∧ n ≤ 19 ∧ 1 ≤ k ∧ k ≤ 3 ∧ 0 < count ∧ 13 ≤ r ∧ r ≤ 24 ∧ 0 < b ∧
            3*n ≤ 4*(n-2) ∧ 3*n ≤ (n-1)^2 ∧ 4*n^2*q ≤ p*f^2 ∧
            B*(4*B-3*D)*q ≤ 4*p*f^2 ∧
            (k = 1 → d+1 = n) ∧ (k = 2 → 2*d = n*(n-3)) ∧ (k = 3 → 6*d = n*(n-1)*(n-5)) ∧
            a * d^2 * 2^k * t^t * k^k = b * Nat.factorial n * Nat.factorial t * Nat.factorial k ∧
            a * (1+u^2) * (97*n)^n < b * (20*u*(n-2))^n)) = true) ∧
      (let q : List ℕ := [375,240,198,190,195,190,190,190,190,190,190,195,195,195,195,198,198,198,198]
       let j : List ℕ := [190,185,180,175,165,160,155,150,145,140,135,130]
       let caps : List ℕ := [20,9500,36000,57000,66000,75000,79000,78000,78000,79000,75000,74000,
         71000,69000,67000,63000,63000]
       let start := fun (v : ℕ × ℕ) =>
         let n := v.1
         let a := v.2
         let e := if n = 1 then 7 else if n < 8 then 10 else 14
         decide (200 < n*a ∧ 2^n*(10*a)^(2*n)*(Nat.factorial n)^4 <
           2^(e*(n*a-200)/100)*(n*a-200)^(2*n))
       let capStart := fun (v : ℕ × ℕ) =>
         let n := v.1
         let z := v.2
         decide (0 < z ∧ z < 1000000 ∧
           2^n*5^(2*n)*(Nat.factorial n)^4*z^(2*n-4) <
           64^(n-2)*(n-2)^(2*n)*1000000^(2*n-4))
       ((List.range' 1 19).zip q).all start = true ∧
       ((List.range' 8 12).zip j).all start = true ∧
       ((List.range' 3 17).zip caps).all capStart = true ∧
       100*(375+135) ≥ (375*135 : ℕ) ∧ 100*(240+165) ≥ (240*165 : ℕ) ∧
       q.length = 19 ∧ (q.drop 2).all (fun a => decide (100 ≤ a ∧ 50*a ≤ 99*100)) = true ∧
       j.length = 12 ∧ j.Pairwise (· > ·) ∧ j.getLast? = some 130 ∧
       caps.length = 17 ∧ (caps.drop 7).all (fun a => decide (63000 ≤ a ∧ a ≤ 79000)) = true ∧
       caps[9]? = some 79000 ∧ (caps.drop 7).sum = 717000) ∧
      (let q : List ℚ := [15/4,13/4,3,11/4,5/2,12/5,23/10]
       q.map (fun x => 1/x) = [4/15,4/13,1/3,4/11,2/5,5/12,10/23] ∧
       (198/100 : ℚ) = 99/50 ∧ (130/100 : ℚ) = 13/10) ∧
      (∀ b k : ℝ, 0 < k → (k ≤ 4*b/7 ↔ 7/4 ≤ b/k) ∧ (k ≤ b/2 ↔ 2 ≤ b/k))) := rfl

theorem verified_bundle :
    SpecGate.dominance_hierarchy ∧
    SpecGate.clifford_coset_averaging ∧
    SpecGate.fourier_matrix_positivity ∧
    SpecGate.removing_invariant_set ∧
    SpecGate.binary_parity_orthogonality ∧
    SpecGate.alternating_submodule_dichotomy ∧
    SpecGate.parity_class_power_mean ∧
    SpecGate.giant_kernel_structural_theorems ∧
    SpecGate.nonsplit_base_capacity_transfer ∧
    SpecGate.split_support_holder ∧
    SpecGate.cubic_operator_bounds ∧
    SpecGate.binary_inner_wreaths_a16_a18 ∧
    SpecGate.dihedral_nine_spaces_and_a4_rigidity ∧
    SpecGate.exact_witnesses_and_tetrahedron ∧
    SpecGate.finite_catalogue_and_certificates :=
  ⟨LiebGap2.dominance_hierarchy,
    LiebGap2.clifford_coset_averaging,
    LiebGap2.fourier_matrix_positivity,
    LiebGap2.removing_invariant_set,
    LiebGap2.binary_parity_orthogonality,
    LiebGap2.alternating_submodule_dichotomy,
    LiebGap2.parity_class_power_mean,
    LiebGap2.giant_kernel_structural_theorems,
    LiebGap2.nonsplit_base_capacity_transfer,
    LiebGap2.split_support_holder,
    LiebGap2.cubic_operator_bounds,
    LiebGap2.binary_inner_wreaths_a16_a18,
    LiebGap2.dihedral_nine_spaces_and_a4_rigidity,
    LiebGap2.exact_witnesses_and_tetrahedron,
    LiebGap2.finite_catalogue_and_certificates⟩

end LiebGap2.Audit

#print axioms LiebGap2.dominance_hierarchy
#print axioms LiebGap2.clifford_coset_averaging
#print axioms LiebGap2.fourier_matrix_positivity
#print axioms LiebGap2.removing_invariant_set
#print axioms LiebGap2.binary_parity_orthogonality
#print axioms LiebGap2.alternating_submodule_dichotomy
#print axioms LiebGap2.parity_class_power_mean
#print axioms LiebGap2.giant_kernel_structural_theorems
#print axioms LiebGap2.nonsplit_base_capacity_transfer
#print axioms LiebGap2.split_support_holder
#print axioms LiebGap2.cubic_operator_bounds
#print axioms LiebGap2.binary_inner_wreaths_a16_a18
#print axioms LiebGap2.dihedral_nine_spaces_and_a4_rigidity
#print axioms LiebGap2.exact_witnesses_and_tetrahedron
#print axioms LiebGap2.finite_catalogue_and_certificates
#print axioms LiebGap2.Audit.spec_gate_dominance_hierarchy
#print axioms LiebGap2.Audit.spec_gate_clifford_coset_averaging
#print axioms LiebGap2.Audit.spec_gate_fourier_matrix_positivity
#print axioms LiebGap2.Audit.spec_gate_removing_invariant_set
#print axioms LiebGap2.Audit.spec_gate_binary_parity_orthogonality
#print axioms LiebGap2.Audit.spec_gate_alternating_submodule_dichotomy
#print axioms LiebGap2.Audit.spec_gate_parity_class_power_mean
#print axioms LiebGap2.Audit.spec_gate_giant_kernel_structural_theorems
#print axioms LiebGap2.Audit.spec_gate_nonsplit_base_capacity_transfer
#print axioms LiebGap2.Audit.spec_gate_split_support_holder
#print axioms LiebGap2.Audit.spec_gate_cubic_operator_bounds
#print axioms LiebGap2.Audit.spec_gate_binary_inner_wreaths_a16_a18
#print axioms LiebGap2.Audit.spec_gate_dihedral_nine_spaces_and_a4_rigidity
#print axioms LiebGap2.Audit.spec_gate_exact_witnesses_and_tetrahedron
#print axioms LiebGap2.Audit.spec_gate_finite_catalogue_and_certificates
#print axioms LiebGap2.Audit.verified_bundle
