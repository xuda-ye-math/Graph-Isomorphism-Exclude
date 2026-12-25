module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholePreimage
public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkOperator

@[expose] public section

/-! # Measure the normalized action of an inner row at the original representative -/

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

abbrev primaryOperator (v : ChiefJob) (a : v.D.activeSlots) (u : v.D.slotFix a) :
    Physical.ActiveEnd v.D a :=
  ((SlotFrame.measuredFourth v.D a).act ((v.D.movingAut a).rangeRestrict u)).toLinearMap

theorem primary_one (v : ChiefJob) (a : v.D.activeSlots) (u : v.D.slotFix a)
    (e : (v.D.movingAut a).rangeRestrict u = 1) : primaryOperator v a u = 1 := by
  unfold primaryOperator
  rw [e]
  exact LinearMap.ext (SlotFrame.measuredFourth v.D a).one

theorem primary_other (v : ChiefJob) (a : v.D.activeSlots) (u : v.D.slotFix a)
    (e : (v.D.movingAut a).rangeRestrict u ≠ 1) :
    primaryOperator v a u = (SlotFrame.moved v.D a u).toLinearMap := by
  unfold primaryOperator
  rw [SlotFrame.fourth_at _ _ _ (fun h => e (Subtype.ext h))]

include h in
theorem primaryTable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)
    (u : ∀ b, (y b).D.slotFix (a b))
    (hu : Scan.Table Γ (fun b => (y b).act (u b).val)) :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => List.finRange (SlotFrame.extent (y b).D (a b)))
      (fun b => LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y b).D (a b))
        (primaryOperator (y b) (a b) (u b))) := by
  let P := fun b => ((y b).D.movingAut (a b)).rangeRestrict (u b) = 1
  apply cases_word (P := P) (trivialAut (layers h) a ha u hu)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have d := h.pull e inc
    have l := (extent (layers d) (fun z => a (e z)) (ha.weaken inc)).congr
      (fun _ => List.length_finRange.symm)
    apply Word.congr (Spectral.Table.constOne (d.data.scalarBasis (fun z => (y (e z)).D))
      l (fun _ => ⟨List.nodup_finRange _,List.mem_finRange⟩))
    intro z
    let F := LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y (e z)).D (a (e z)))
    have m := primary_one (y (e z)) (a (e z)) (u (e z)) z.property
    exact congrArg (Spectral.encode (y (e z)).D.scalarBasis
      (List.finRange (SlotFrame.extent (y (e z)).D (a (e z)))))
      ((congrArg F m).trans (map_one F)).symm
  let e := @Subtype.val α (fun b => ¬P b)
  apply Word.congr (Word.reindex (measuredTable h a ha u hu) e)
  intro z
  let F := LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y (e z)).D (a (e z)))
  have m := primary_other (y (e z)) (a (e z)) (u (e z)) z.property
  exact congrArg (Spectral.encode (y (e z)).D.scalarBasis
    (List.finRange (SlotFrame.extent (y (e z)).D (a (e z))))) (congrArg F m.symm)

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
