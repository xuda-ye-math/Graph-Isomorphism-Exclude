module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Actual
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Numbered

@[expose] public section

/-!
# The precise local model selected at an installed row

Expose the local slot actions, the numbered coordinate stabilizer and
its quotient basis separately. The numbering is kept even when the
caller only asks for one fixed row. All numerical bounds come from the
same field and the same chief series as the displayed table.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates GI.FiniteAlgebra Decompose.Effective
open Join.Quartic GI.Bound.CurrentTop
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} [Nontrivial N.V] (C : N.Chief)

variable [DecidableEq P]

abbrev rawChart := C.indexedFamily.chartOver C.label_cap

abbrev rawAction (r : Fin C.lineRows.length) :=
  C.indexedFamily.actionOver C.label_cap (C.indexedOrder r)

abbrev fieldEquality : DecidableEq N.powerBase.K := fun x y =>
  decidable_of_iff (C.scalarBasis.equivFun x = C.scalarBasis.equivFun y)
    C.scalarBasis.equivFun.injective.eq_iff

omit [DecidableEq P] in
theorem active_cap : 2 ^ Fintype.card C.activeSlots ≤ N.action.weight := by
  have h : ∀ i : C.activeSlots, 2 ≤ finrank N.powerBase.K
      (Fin (C.refinement.dim (.inl i)) → N.powerBase.K) := by
    intro i
    rw [finrank_pi,Fintype.card_fin]
    exact (C.refinement_degree i).1
  have hw : finrank N.powerBase.K (N.powerBase.K ⊗[N.powerBase.K] N.V) =
      N.action.weight := by
    rw [finrank_baseChange,N.powerBase_dimension (N.commutant_field C.simple C.positive)]
  exact (positions (π := C.activePerm) (C.refined N.powerBase.K) h).trans_eq hw

variable (main : GI.CFSG.Factors)

def localFactor (j : C.activeSlots) :
    (Join.moving (π := C.activePerm) (C.refined N.powerBase.K)).LocalSlot j (20282 * eta d) :=
  letI := C.fieldEquality
  (Join.moving (π := C.activePerm) (C.refined N.powerBase.K)).localSlot j N.gens N.generated
    ((C.basedData C.activeRows C.activeRows_spec).linear j)
    (C.relative_order N.powerBase.K main j)

def localBasisModel (r : Fin C.lineRows.length) : (C.rawAction r).LocalModel (20282 * eta d) :=
  letI := C.fieldEquality
  (model (π := C.activePerm) (C.refined N.powerBase.K) C.indexedLines C.label_cap
    (C.indexedOrder r) (C.localFactor main) C.activeRows C.activeRows_spec.full
    C.activeRows_spec.nodup C.active_cap).inBasis (C.columns (C.solverLabel r)).quotientBasis

theorem localBasisModel_respects (r : Fin C.lineRows.length) :
    (C.localBasisModel main r).Respects :=
  letI := C.fieldEquality
  ((model (π := C.activePerm) (C.refined N.powerBase.K) C.indexedLines C.label_cap
    (C.indexedOrder r) (C.localFactor main) C.activeRows C.activeRows_spec.full
    C.activeRows_spec.nodup C.active_cap).inBasis_respects
      (C.columns (C.solverLabel r)).quotientBasis).mpr <|
  relative_model (π := C.activePerm) (C.refined N.powerBase.K) C.indexedLines C.label_cap
    (C.indexedOrder r) (C.localFactor main) C.activeRows C.activeRows_spec.full
    C.activeRows_spec.nodup C.active_cap C.invisible_perm

end GI.Vector.Affine.Frame.Chief
