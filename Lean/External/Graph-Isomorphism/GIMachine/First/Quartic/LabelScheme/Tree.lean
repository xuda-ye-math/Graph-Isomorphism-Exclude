module

public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# A binary fold with framed left children

A fork serializes its prefix followed by a pair of child answers.
Framing a left answer doubles its contribution to the length. A separate
weight tracks that asymmetry, while the ordinary number of leaves pays
for the instruction count.
-/

namespace GI.RAM.First.Quartic.LabelScheme.Tree

open First.Labels

universe u

inductive Choice (ι : Type u)
  | leaf
  | fork (pre : Bits) (lo hi : ι)

structure System (ι : Type u) where
  key : ι → Bits
  answer : ι → Bits
  size : ι → ℕ
  weight : ι → ℕ
  room : ι → ℕ
  branch : ι → Choice ι

variable {ι : Type u} (S : System ι)

structure Fork (i : ι) (pre : Bits) (l r : ι) : Prop where
  left : S.room l ≤ S.room i
  right : S.room r ≤ S.room i
  bounded : pre.length + 1 ≤ S.room i
  total : S.size l + S.size r = S.size i
  paid : 2 * S.weight l + S.weight r ≤ S.weight i
  output : S.answer i = pre ++ pair (S.answer l) (S.answer r)

def Correct (i : ι) : Choice ι → Prop
  | .leaf => S.size i = 1 ∧ (S.answer i).length ≤ S.room i
  | .fork pre l r => Fork S i pre l r

structure Valid : Prop where
  positive : ∀ i, 1 ≤ S.size i
  nonzero : ∀ i, 1 ≤ S.weight i
  small : ∀ i, (S.key i).length ≤ S.room i
  step : ∀ i, Correct S i (S.branch i)

def ceiling (i : ι) := 2 * S.weight i * S.room i + S.room i

variable {S}

theorem Fork.limits {i : ι} {pre : Bits} {l r : ι} (h : Fork S i pre l r) :
    ceiling S l ≤ ceiling S i ∧ ceiling S r ≤ ceiling S i := by
  have hp := h.paid
  exact ⟨Nat.add_le_add (Nat.mul_le_mul (by omega) h.left) h.left,
    Nat.add_le_add (Nat.mul_le_mul (by omega) h.right) h.right⟩

theorem Valid.out (h : Valid S) (i : ι) {b : ℕ} (hb : S.room i ≤ b) :
    (S.answer i).length + b ≤ 2 * S.weight i * b := by
  induction i using (measure S.size).wf.induction with
  | h i ih =>
    have e := h.step i
    cases he : S.branch i with
    | leaf =>
      rw [he] at e
      have ha : (S.answer i).length ≤ S.room i := e.2
      exact (show (S.answer i).length + b ≤ 2*b by omega).trans
        (Nat.mul_le_mul_right _ (by have := h.nonzero i; omega))
    | fork p l r =>
      rw [he] at e
      have f : Fork S i p l r := e
      have eq := f.total
      have hl := ih l (show S.size l < S.size i by have := h.positive r; omega)
        (f.left.trans hb)
      have hr := ih r (show S.size r < S.size i by have := h.positive l; omega)
        (f.right.trans hb)
      have ht := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 f.paid)
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at ht hl hr ⊢
      have := f.bounded
      rw [f.output,List.length_append,pair_length]
      omega

theorem Valid.bounds (h : Valid S) (i : ι) :
    (S.key i).length ≤ ceiling S i ∧ (S.answer i).length ≤ ceiling S i := by
  have := h.out i le_rfl
  have := h.small i
  unfold ceiling
  omega

end GI.RAM.First.Quartic.LabelScheme.Tree
