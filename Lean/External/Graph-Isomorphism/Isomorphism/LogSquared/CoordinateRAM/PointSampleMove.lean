module

public import Isomorphism.LogSquared.CoordinateRAM.PointSampleOperator
public import Isomorphism.LogSquared.CoordinateRAM.PointSampleEquivariant
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Diagonal.Power

@[expose] public section

/-! # Compute the stabilizer action on arbitrary native vectors from permutation tables -/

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

abbrev move (z : ChiefJob) (j : Index z) (g : stabilizerAt z j) :=
  ((family z).fixed (atRow z j)).act g

include h hi

theorem applyMove (g : ∀ b, stabilizerAt (y b) (i b))
    (hg : Scan.Table Γ (fun b => rowAct (y b) (i b) (g b)))
    (v : ∀ b, rowSpace (y b) (i b)) (hv : Word Γ (fun b => encode (y b) (i b) (v b))) :
    Word Γ (fun b => encode (y b) (i b) (move (y b) (i b) (g b) (v b))) := by
  obtain ⟨s,t⟩ := readProjectors y h i hi
  have m := (layers h).fourthActionMatrix (fun b => (g b).val) hg
  apply (applyBlock h i s t (fun b => (y b).N.fourthAction.act (g b).val) m v hv).congr
  intro b
  exact congrArg (encode (y b) (i b)) (action (y b).D (y b).covers (y b).main
    (atRow (y b) (i b)) (s b) (g b) (v b))

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
