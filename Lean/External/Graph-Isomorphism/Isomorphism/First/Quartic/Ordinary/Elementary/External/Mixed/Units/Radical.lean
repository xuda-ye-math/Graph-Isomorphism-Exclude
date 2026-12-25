module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Lift
public import GIMachine.Quartic.Affine.Operators.Constants
public import GIMachine.Quartic.Affine.Radical.Result

@[expose] public section

/-!
# The precise ordered radical basis of a prime algebra

In the two-copy test the coefficient field is already the prime field.
The scalar tower has a singleton first basis. Flattening the resulting
pair of indices therefore preserves every basis vector in order, so
the radical algorithm returns the same rows before echelon reduction.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.Radical

section

variable {p m n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]

private theorem rows_agree (a : Basis (Fin m) (ZMod p) A) (b : Basis (Fin n) (ZMod p) A)
    (hlen : m = n) (he : ∀ i j, i.val = j.val → a i = b j) :
    radicalRows a = radicalRows b := by
  subst m
  have h : a = b := by
    ext i
    exact he i i rfl
  rw [h]

theorem radical_singleton (b : Basis (Fin n) (ZMod p) A) :
    radicalBasis (Basis.singleton (Fin 1) (ZMod p)) b = basisRows b (radicalRows b) := by
  unfold radicalBasis
  apply congrArg (basisRows b)
  apply rows_agree _ _ (Nat.one_mul n)
  intro i j hij
  rw [Basis.reindex_apply,Basis.smulTower_apply,Basis.singleton_apply,one_smul]
  apply congrArg b
  let ij : Fin 1 × Fin n := finProdFinEquiv.symm i
  have hh : ij.2.val + n * ij.1.val = i.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  rw [show ij.1.val = 0 by omega,Nat.mul_zero,Nat.add_zero] at hh
  exact Fin.ext (hh.trans hij)

end

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b)
include h

theorem radical_basis :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (b i)).tests
      (radicalBasis (Basis.singleton (Fin 1) (ZMod (p i))) (b i))) := by
  have hr := GI.RAM.Quartic.Affine.Radical.radicalRows b h.prime h.size h.table_word
  have hb := Elimination.echelon (fun i => (Coordinates.fromBasis (b i)).tests)
    (fun i => radicalRows (b i)) h.prime h.width hr
  exact hb.congr (fun i => by rw [radical_singleton]; rfl)


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
