module

public import BESPi8.RowCheck

@[expose] public section

namespace BESPi8

inductive BTree (α : Type) where
  | leaf (x : α) : BTree α
  | node (l r : BTree α) : BTree α
  deriving DecidableEq, Repr

def BTree.get {α : Type} : BTree α → ℕ → α
  | .leaf x, _ => x
  | .node l r, n => if n % 2 == 0 then l.get (n / 2) else r.get (n / 2)

def BTree.toListAux {α : Type} : BTree α → List α → List α
  | .leaf x, acc => x :: acc
  | .node l r, acc => l.toListAux (r.toListAux acc)

def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf x => P x
  | .node l r => l.All P ∧ r.All P

def BTree.allBool {α : Type} (f : α → Bool) : BTree α → Bool
  | .leaf x => f x
  | .node l r => l.allBool f && r.allBool f

def BTree.allBool2 {α β : Type} (f : α → β → Bool) : BTree α → BTree β → Bool
  | .leaf a, .leaf b => f a b
  | .node l1 r1, .node l2 r2 => l1.allBool2 f l2 && r1.allBool2 f r2
  | _, _ => false

def BTree.All2 {α β : Type} (P : α → β → Prop) (t1 : BTree α) (t2 : BTree β) : Prop :=
  t1.All (fun a => t2.All (fun b => P a b))

theorem BTree.mem_toListAux_of_mem_acc {α : Type} (t : BTree α) {acc : List α} {x : α}
    (hx : x ∈ acc) : x ∈ t.toListAux acc := by
  induction t generalizing acc with
  | leaf y => exact List.mem_cons_of_mem y hx
  | node l r ihl ihr => exact ihl (ihr hx)

theorem BTree.get_mem_toListAux {α : Type} (t : BTree α) (acc : List α) (n : ℕ) :
    t.get n ∈ t.toListAux acc := by
  induction t generalizing acc n with
  | leaf x => exact List.mem_cons_self
  | node l r ihl ihr =>
    unfold BTree.get BTree.toListAux
    by_cases h : (n % 2 == 0) = true
    · simp only [h, ↓reduceIte]
      exact ihl (r.toListAux acc) (n / 2)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact l.mem_toListAux_of_mem_acc (ihr acc (n / 2))

theorem BTree.toListAux_append {α : Type} (t : BTree α) (acc : List α) :
    t.toListAux acc = t.toListAux [] ++ acc := by
  induction t generalizing acc with
  | leaf x => rfl
  | node l r ihl ihr =>
    unfold BTree.toListAux
    rw [ihl (r.toListAux acc), ihl (r.toListAux []), ihr acc, List.append_assoc]

theorem BTree.toListAux_node_nil {α : Type} (l r : BTree α) :
    (BTree.node l r).toListAux [] = l.toListAux [] ++ r.toListAux [] := by
  rw [BTree.toListAux, BTree.toListAux_append]

theorem BTree.all_get {α : Type} {P : α → Prop} {t : BTree α} (h : t.All P) (n : ℕ) :
    P (t.get n) := by
  induction t generalizing n with
  | leaf x => exact h
  | node l r ihl ihr =>
    unfold BTree.get
    by_cases he : (n % 2 == 0) = true
    · simp only [he, ↓reduceIte]
      exact ihl h.1 (n / 2)
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact ihr h.2 (n / 2)

theorem BTree.all_of_allBool {α : Type} {f : α → Bool} {P : α → Prop}
    (h : ∀ x, f x = true → P x) : ∀ {t : BTree α}, t.allBool f = true → t.All P
  | .leaf x, hb => h x hb
  | .node l r, hb => by
    rw [BTree.allBool, Bool.and_eq_true] at hb
    exact ⟨BTree.all_of_allBool h hb.1, BTree.all_of_allBool h hb.2⟩

theorem BTree.all_of_allBool2 {α β : Type} {f : α → β → Bool} {P : α → Prop}
    (h : ∀ a b, f a b = true → P a) :
    ∀ {t : BTree α} {w : BTree β}, t.allBool2 f w = true → t.All P
  | .leaf a, .leaf b, hb => h a b hb
  | .node l1 r1, .node l2 r2, hb => by
    rw [BTree.allBool2, Bool.and_eq_true] at hb
    exact ⟨BTree.all_of_allBool2 h hb.1, BTree.all_of_allBool2 h hb.2⟩
  | .leaf _, .node _ _, hb => by simp [BTree.allBool2] at hb
  | .node _ _, .leaf _, hb => by simp [BTree.allBool2] at hb

theorem BTree.all_mem_toListAux {α : Type} {P : α → Prop} {t : BTree α} {acc : List α}
    (ht : t.All P) (ha : ∀ x ∈ acc, P x) : ∀ x ∈ t.toListAux acc, P x := by
  induction t generalizing acc with
  | leaf y =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h'
    · exact ht
    · exact ha x h'
  | node l r ihl ihr =>
    exact ihl ht.1 (ihr ht.2 ha)

theorem BTree.all_of_toList {α : Type} {P : α → Prop} {t : BTree α} {l : List α}
    (heq : t.toListAux [] = l) (ht : t.All P) : ∀ x ∈ l, P x := by
  rw [← heq]
  exact BTree.all_mem_toListAux ht (by simp)

theorem BTree.all2_get {α β : Type} {P : α → β → Prop} {t1 : BTree α} {t2 : BTree β}
    (h : BTree.All2 P t1 t2) (i j : ℕ) : P (t1.get i) (t2.get j) :=
  BTree.all_get (BTree.all_get h i) j

theorem BTree.all2_node_left {α β : Type} {P : α → β → Prop} {l r : BTree α} {t2 : BTree β}
    (hl : BTree.All2 P l t2) (hr : BTree.All2 P r t2) : BTree.All2 P (.node l r) t2 :=
  ⟨hl, hr⟩

theorem BTree.all2_node_right {α β : Type} {P : α → β → Prop} {t1 : BTree α} {l r : BTree β}
    (hl : BTree.All2 P t1 l) (hr : BTree.All2 P t1 r) : BTree.All2 P t1 (.node l r) := by
  induction t1 with
  | leaf a => exact ⟨hl, hr⟩
  | node l1 r1 ihl ihr => exact ⟨ihl hl.1 hr.1, ihr hl.2 hr.2⟩

theorem BTree.all2_leaf_left {α β : Type} {P : α → β → Prop} {a : α} {t2 : BTree β}
    (h : t2.All (P a)) : BTree.All2 P (.leaf a) t2 := h

theorem BTree.all2_leaf_right {α β : Type} {P : α → β → Prop} {t1 : BTree α} {b : β}
    (h : t1.All (fun a => P a b)) : BTree.All2 P t1 (.leaf b) := h

theorem BTree.all2_symm {α : Type} {P : α → α → Prop}
    (hsym : ∀ a b, P a b → P b a) {t1 t2 : BTree α}
    (h : BTree.All2 P t1 t2) : BTree.All2 P t2 t1 := by
  induction t2 with
  | leaf b =>
    induction t1 with
    | leaf a => exact hsym a b h
    | node l1 r1 ihl ihr => exact ⟨ihl h.1, ihr h.2⟩
  | node l2 r2 ihl ihr =>
    exact ⟨ihl (by
        clear ihl ihr
        induction t1 with
        | leaf a => exact h.1
        | node l1 r1 il ir => exact ⟨il h.1, ir h.2⟩),
      ihr (by
        clear ihl ihr
        induction t1 with
        | leaf a => exact h.2
        | node l1 r1 il ir => exact ⟨il h.1, ir h.2⟩)⟩

def BTree.all2Bool {α β γ : Type} (f : α → β → γ → Bool)
    (t1 : BTree α) (t2 : BTree β) (w : BTree (BTree γ)) : Bool :=
  t1.allBool2 (fun a w2 => t2.allBool2 (fun b g => f a b g) w2) w

theorem BTree.all2_of_all2Bool {α β γ : Type} {f : α → β → γ → Bool} {P : α → β → Prop}
    (h : ∀ a b g, f a b g = true → P a b)
    {t1 : BTree α} {t2 : BTree β} {w : BTree (BTree γ)}
    (hb : BTree.all2Bool f t1 t2 w = true) : BTree.All2 P t1 t2 :=
  BTree.all_of_allBool2 (fun a _ hw2 => BTree.all_of_allBool2 (h a) hw2) hb

theorem BTree.all_mono {α : Type} {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    ∀ {t : BTree α}, t.All P → t.All Q
  | .leaf x, hx => h x hx
  | .node _ _, ⟨hl, hr⟩ => ⟨BTree.all_mono h hl, BTree.all_mono h hr⟩

end BESPi8
