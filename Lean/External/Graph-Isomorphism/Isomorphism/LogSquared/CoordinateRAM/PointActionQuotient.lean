module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionCalls

@[expose] public section

/-! # Descend an arbitrary compatible ambient matrix through the measured projection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))



def Lifted (Γ : Formula.Context α) {y : α → ChiefJob} (i : ∀ b, Index (y b))
    (U : ∀ b, End (y b).N.powerBase.K (rowSpace (y b) (i b))) : Prop :=
  ∃ T : ∀ b, End (y b).N.powerBase.K (y b).N.Fourth,
    Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.fourthRows)
      (fun b => LinearMap.toMatrixAlgEquiv (y b).N.ambientFourthBasis (T b)) ∧
    ∀ b v, (rowProjection (y b) (i b)).q (T b v) = U b ((rowProjection (y b) (i b)).q v)

variable (U : ∀ b, End (y b).N.powerBase.K (rowSpace (y b) (i b)))
    (a : Lifted Γ i U)

include h hi a

theorem applyLift (v : ∀ b, rowSpace (y b) (i b))
    (hv : Word Γ (fun b => encode (y b) (i b) (v b))) :
    Word Γ (fun b => encode (y b) (i b) (U b (v b))) := by
  let T := a.choose
  have ht := a.choose_spec.1
  have he := a.choose_spec.2
  let s := (readProjectors y h i hi).choose
  have w := (readProjectors y h i hi).choose_spec
  apply (applyBlock h i s w T ht v hv).congr
  intro b
  exact congrArg (encode (y b) (i b)) ((he b ((s b).columns.inc (v b))).trans
    (congrArg (U b) ((s b).columns.same (v b))))

theorem liftEntry (r t : ∀ b, Fin (size (y b) (i b)))
    (hr : Num Γ (fun b => (r b).val)) (ht : Num Γ (fun b => (t b).val)) :
    Word Γ (fun b => Elimination.row (Coordinates.fromBasis (y b).D.scalarBasis).tests
      ((nativeBasis (y b) (i b)).repr (U b (nativeBasis (y b) (i b) (t b))) (r b))) := by
  let s := (readProjectors y h i hi).choose
  have w := (readProjectors y h i hi).choose_spec
  have k := measured h i s w
  let v := fun b => nativeBasis (y b) (i b) (t b)
  have hv := k.encode (v := v) (k.vector (r := t) ht)
  have out := applyLift h i hi U a v hv
  have hw := k.decode (v := fun b => U b (v b)) out
  exact k.coefficient (v := fun b => U b (v b)) hw (r := r) hr

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
