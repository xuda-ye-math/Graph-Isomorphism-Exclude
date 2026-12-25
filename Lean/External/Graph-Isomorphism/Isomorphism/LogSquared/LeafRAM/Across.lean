module

public import Isomorphism.LogSquared.CoordinateRAM.PointSampleEquivariant
public import Isomorphism.LogSquared.CoordinateRAM.PointSampleBasis

@[expose] public section

/-! # Linear transport between distinct displayed rows -/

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

include h in
theorem applyAcross (j : ∀ b, Index (y b)) (s : ∀ b, (rowProjection (y b) (i b)).Split) (t : Projected Γ i s)
    (s' : ∀ b, (rowProjection (y b) (j b)).Split) (t' : Projected Γ j s')
    (T : ∀ b, End (y b).N.powerBase.K (y b).N.Fourth)
    (ht : Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.fourthRows)
      (fun b => LinearMap.toMatrixAlgEquiv (y b).N.ambientFourthBasis (T b)))
    (v : ∀ b, rowSpace (y b) (i b)) (hv : Word Γ (fun b => encode (y b) (i b) (v b))) :
    Word Γ (fun b => encode (y b) (j b) ((s' b).columns.q (T b ((s b).columns.inc (v b))))) := by
  have k := measured h i s t
  have f := h.data.scalarBasis (fun b => (y b).D)
  have l := (layers h).fourthLength
  have z : GI.RAM.Quartic.Columns.Vector Γ (fun b => (y b).D.scalarBasis)
      (fun b => (y b).N.ambientFourthBasis) (fun b => (y b).N.fourthRows)
      (fun b => (s b).columns.inc (v b)) := GI.RAM.Quartic.Columns.sectionVector (fun b => (s b).columns) f (w := v)
    (k.decode (v := v) hv)
  have w : GI.RAM.Quartic.Columns.Vector Γ (fun b => (y b).D.scalarBasis)
      (fun b => (y b).N.ambientFourthBasis) (fun b => (y b).N.fourthRows)
      (fun b => T b ((s b).columns.inc (v b))) := GI.RAM.Quartic.Columns.Vector.transform
    (a := fun b => (y b).N.ambientFourthBasis) (z := fun b => (s b).columns.inc (v b))
    (T := T) f l (fun b => (y b).N.fourthRows_spec) z ht
  exact (measured h j s' t').encode (v := fun b => (s' b).columns.q (T b ((s b).columns.inc (v b))))
    (GI.RAM.Quartic.Columns.projection (fun b => (s' b).columns) f l
      (fun b => (y b).N.fourthRows_spec) t' (z := fun b => T b ((s b).columns.inc (v b))) w)

open GI.LogSquared.Models
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    [Nontrivial N.V] [DecidableEq P] (C : N.Chief) (c : CoverFacts) (main : GI.CFSG)
    (a b : (joined C c main).I)

theorem across_eq (s : (joinedColumns C c main a).Split)
    (g : N.G) (hg : (joined C c main).labels.act a g = b)
    (v : (joined C c main).W a) :
    (joinedColumns C c main b).q (N.fourthAction.act g (s.columns.inc v)) =
      (joined C c main).transfer g hg v := by
  have u := ((joined C c main).transfer_eq hg (N.fourthExtension (s.columns.inc v))).symm
  exact (congrArg ((joined C c main).q b) (N.fourthExtension_act g (s.columns.inc v))).trans
    (u.trans (congrArg ((joined C c main).transfer g hg) (s.columns.same v)))

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
