module

public import GIMachine.Quartic.Affine.Radical.Coordinates
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Access

@[expose] public section

/-!
# Reading the multiplication table

A block consists of one list header and n rows with n entries
each. The number of unary fields is constant within a table,
even though the numbers of bits of individual blocks can differ.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Module Formula First.Restrict First.Quartic.Inflation.Affine GI.FiniteAlgebra

section Encoding

variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (b : Basis (Fin n) (ZMod p) A)

def stride (n : ℕ) := n * (n+1) + 1

theorem skipBlock (i : Fin n) (w : Bits) (k : ℕ) :
    afterFields (block b i ++ w) (stride n + k) = afterFields w k := by
  change afterFields (Coeff.matrix (List.finRange n) (List.finRange n)
    (fun j k => (FiniteAlgebra.Radical.regular b (b i)).transpose j k) ++ w) (stride n + k) = _
  rw [Coeff.matrix_eq, List.append_assoc, stride, Nat.succ_add, after_succ]
  have h : ∀ j u m, afterFields (Coeff.vector (List.finRange n)
      ((FiniteAlgebra.Radical.regular b (b i)).transpose j) ++ u) (n+1+m) = afterFields u m := by
    intro j u m
    simpa only [List.length_finRange] using Coeff.skip_vector (List.finRange n)
      ((FiniteAlgebra.Radical.regular b (b i)).transpose j) u m
  simpa only [List.length_finRange] using skipMany (List.finRange n) _ h w k

theorem table_block (i : Fin n) :
    let tail := afterFields (table b) (i.val * stride n + 1)
    before tail (afterFields tail (stride n)) = block b i := by
  obtain ⟨w,he⟩ := suffixAt (List.finRange n) (block b) (skipBlock b)
    (i.cast List.length_finRange.symm)
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.val_cast] at he
  change afterFields ((List.finRange n).flatMap (block b)) (i.val * stride n) = block b i ++ w at he
  have hs : afterFields (block b i ++ w) (stride n) = w := skipBlock b i w 0
  dsimp only
  rw [table_eq, after_succ, he, hs, before_append]

end Encoding

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a))

theorem block_word (hn : Num Γ n) (ht : Word Γ (fun a => table (b a)))
    (i : ∀ a, Fin (n a)) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => Coeff.finMatrix (FiniteAlgebra.Radical.regular (b a) (b a (i a))).transpose) := by
  let one := Num.const Γ 1
  have k := (hn.mul (hn.add one)).add one
  have tail := ht.afterFields ((hi.mul k).add one)
  exact (before_word tail (tail.afterFields k)).congr fun a => table_block (b a) (i a)

theorem table_at (hn : Num Γ n) (ht : Word Γ (fun a => table (b a)))
    (i j k : ∀ a, Fin (n a)) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) (hk : Num Γ (fun a => (k a).val)) :
    Coeff Γ (fun a => FiniteAlgebra.Radical.regular (b a) (b a (i a)) (j a) (k a)) :=
  entry hn (block_word b hn ht i hi) k j hk hj

theorem regular_basis_word (hn : Num Γ n) (ht : Word Γ (fun a => table (b a)))
    (i : ∀ a, Fin (n a)) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => Coeff.finMatrix (FiniteAlgebra.Radical.regular (b a) (b a (i a)))) := by
  have h := block_word b hn ht i hi
  unfold Coeff.finMatrix at h
  exact Coeff.transpose (Coeff.fin_length hn) h

end GI.RAM.Quartic.Affine.Radical
