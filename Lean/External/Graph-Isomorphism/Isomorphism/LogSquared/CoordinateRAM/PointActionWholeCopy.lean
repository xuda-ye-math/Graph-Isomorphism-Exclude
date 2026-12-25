module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeTensor

@[expose] public section

/-! # Normalize the returned action at the identity automorphism -/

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



open GI.Vector.Coordinates
abbrev copyOp (v : ChiefJob) (a : v.D.activeSlots) (g : v.D.slotFix (Physical.first v.D a)) :=
  Physical.bringBack v.D a (primaryOperator v (Physical.first v.D a) g)

theorem copy_one (v : ChiefJob) (a : v.D.activeSlots) (g : v.D.slotFix (Physical.first v.D a))
    (e : (v.D.movingAut (Physical.first v.D a)).rangeRestrict g = 1) : copyOp v a g = 1 := by
  unfold copyOp
  rw [primary_one _ _ _ e]
  apply LinearMap.ext
  intro w
  exact (fourth v.N.powerBase.K (Physical.toFirst v.D a)).symm_apply_apply w

theorem copy_other (v : ChiefJob) (a : v.D.activeSlots) (g : v.D.slotFix (Physical.first v.D a))
    (e : (v.D.movingAut (Physical.first v.D a)).rangeRestrict g ≠ 1) :
    copyOp v a g = (fourth v.N.powerBase.K (Physical.across v.D a g)).toLinearMap := by
  unfold copyOp
  rw [primary_other _ _ _ e]
  exact (Physical.fourth_returned (Physical.toFirst v.D a)
    (SlotFrame.action v.D (Physical.first v.D a) g)).symm

include h in
theorem copyTable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)
    (u : ∀ b, (y b).D.slotFix (Physical.first (y b).D (a b)))
    (hu : Scan.Table Γ (fun b => (y b).act (u b).val)) :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => List.finRange (SlotFrame.extent (y b).D (a b)))
      (fun b => LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y b).D (a b))
        (copyOp (y b) (a b) (u b))) := by
  let P := fun b => ((y b).D.movingAut (Physical.first (y b).D (a b))).rangeRestrict (u b) = 1
  apply cases_word (P := P) (trivialAut (layers h) _ (orbitData (layers h) a ha).1 u hu)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have d := h.pull e inc
    have l := (extent (layers d) (fun z => a (e z)) (ha.weaken inc)).congr
      (fun _ => List.length_finRange.symm)
    apply Word.congr (Spectral.Table.constOne (d.data.scalarBasis (fun z => (y (e z)).D))
      l (fun _ => ⟨List.nodup_finRange _,List.mem_finRange⟩))
    intro z
    let F := LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y (e z)).D (a (e z)))
    have m := copy_one (y (e z)) (a (e z)) (u (e z)) z.property
    exact congrArg (Spectral.encode (y (e z)).D.scalarBasis
      (List.finRange (SlotFrame.extent (y (e z)).D (a (e z)))))
      ((congrArg F m).trans (map_one F)).symm
  let e := @Subtype.val α (fun b => ¬P b)
  apply Word.congr (Word.reindex (acrossTable h a ha u hu) e)
  intro z
  let F := LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y (e z)).D (a (e z)))
  have m := copy_other (y (e z)) (a (e z)) (u (e z)) z.property
  exact congrArg (Spectral.encode (y (e z)).D.scalarBasis
    (List.finRange (SlotFrame.extent (y (e z)).D (a (e z))))) (congrArg F m.symm)


end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
