module

public import GIMachine.Auxiliary.SingleExponential.Operators.Paths.Plane

@[expose] public section

/-!
# The scalar slots and corner slots of a cell

The scalar slot precedes the target corner and follows the source
corner. Record these orders directly in the product bases.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Position.Batches GI.RAM.Auxiliary.SingleExponential.Components
open Endpoints Ideals Aggregate Module MulOpposite

noncomputable section

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]
    (I : CellInput P R x y) {m n : ℕ}
    (b : Basis (Fin m) (ZMod p) (Corner I.w₀.2))
    (c : Basis (Fin n) (ZMod p) (Corner I.v.2))

theorem scalarP (j : Fin 1) :
    ((cellABasis I b).2 (j.castAdd m)).val = I.diagP 1 0 := by
  dsimp only [cellABasis]
  erw [Basis.map_apply, Basis.reindex_apply, Equiv.symm_trans_apply _ finSumFinEquiv,
    finSumFinEquiv_symm_apply_castAdd]
  let z := (Basis.singleton Unit (ZMod p)).prod b (Sum.inl ())
  change I.diagP z.1 z.2 = _
  simp only [z, Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Basis.singleton_apply]

theorem cornerP (j : Fin m) :
    ((cellABasis I b).2 (j.natAdd 1)).val = I.diagP 0 (b j) := by
  dsimp only [cellABasis]
  erw [Basis.map_apply, Basis.reindex_apply, Equiv.symm_trans_apply _ finSumFinEquiv,
    finSumFinEquiv_symm_apply_natAdd]
  let z := (Basis.singleton Unit (ZMod p)).prod b (Sum.inr j)
  change I.diagP z.1 z.2 = _
  simp only [z, Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd]

theorem cornerR (j : Fin n) :
    ((cellBBasis I c).2 (j.castAdd 1)).val = I.diagR (c j) 0 := by
  dsimp only [cellBBasis]
  erw [Basis.map_apply, Basis.reindex_apply, Equiv.symm_trans_apply _ finSumFinEquiv,
    finSumFinEquiv_symm_apply_castAdd]
  let z := c.prod (Basis.singleton Unit (ZMod p)) (Sum.inl j)
  change I.diagR z.1 z.2 = _
  simp only [z, Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd]

theorem scalarR (j : Fin 1) :
    ((cellBBasis I c).2 (j.natAdd n)).val = I.diagR 0 1 := by
  dsimp only [cellBBasis]
  erw [Basis.map_apply, Basis.reindex_apply, Equiv.symm_trans_apply _ finSumFinEquiv,
    finSumFinEquiv_symm_apply_natAdd]
  let z := c.prod (Basis.singleton Unit (ZMod p)) (Sum.inr ())
  change I.diagR z.1 z.2 = _
  simp only [z, Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, Basis.singleton_apply]

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
