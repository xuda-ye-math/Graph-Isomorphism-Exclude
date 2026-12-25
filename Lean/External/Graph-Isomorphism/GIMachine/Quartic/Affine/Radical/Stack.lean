module

public import GIMachine.Quartic.Affine.Radical.Index
public import GIMachine.Quartic.Affine.Radical.Triangle
public import GIMachine.Quartic.Elimination.Size
public import GIMachine.Quartic.Aligned.Common.Fields
public import GIReduce.Query.Bounds

@[expose] public section

/-!
# The first coefficients of a polynomial matrix

Each frame contains one square matrix over the prime field. The
field count in a frame is fixed, although the bit length depends on
the canonical residues. The dimension may be zero.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Formula Polynomial Aligned.Common

def stack {p n : ℕ} (m : ℕ) (A : Square n (ZMod p)[X]) :=
  Aligned.Common.fields (List.ofFn fun i : Fin m => Coeff.finMatrix (part A i.val))

def room (p n m : ℕ) := m * (2 * Elimination.capacity p n n + 1)

theorem stack_bound {p n : ℕ} [Fact p.Prime] (m : ℕ) (A : Square n (ZMod p)[X]) :
    (stack m A).length ≤ room p n m := by
  unfold stack Aligned.Common.fields room
  conv_rhs => rw [← List.length_ofFn (f := fun i : Fin m => Coeff.finMatrix (part A i.val))]
  apply Query.flatMap_length_le
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  rw [Driver.frame_length]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  simpa only [Elimination.capacity, Coeff.finMatrix, List.length_finRange] using
    Coeff.matrix_length (List.finRange n) (List.finRange n) (part A i.val)

variable {α : Type} {Γ : Context α} {p m n : α → ℕ}
    {A : ∀ a, Square (n a) (ZMod (p a))[X]}

theorem room_num (hp : Num Γ p) (hn : Num Γ n) (hm : Num Γ m) :
    Num Γ (fun a => room (p a) (n a) (m a)) :=
  hm.mul (((Num.const _ 2).mul (Elimination.capacity_num hp hn hn)).add (Num.const _ 1))

theorem stack_word (hm : Num Γ m)
    (h : Word (Γ.bindFin m) (fun z => Coeff.finMatrix (part (A z.1) z.2.val))) :
    Word Γ (fun a => stack (m a) (A a)) :=
  Fields.tabulate (f := fun a (i : Fin (m a)) => Coeff.finMatrix (part (A a) i.val)) hm h

theorem stack_at (h : Word Γ (fun a => stack (m a) (A a))) {d : α → ℕ}
    (hd : Num Γ d) (hb : ∀ a, d a < m a) :
    Word Γ (fun a => Coeff.finMatrix (part (A a) (d a))) := by
  apply (Fields.read_word h hd).congr
  intro a
  rw [stack, Fields.read_fields _ _ (by rw [List.length_ofFn]; exact hb a), List.getElem_ofFn]

end GI.RAM.Quartic.Affine.Radical
