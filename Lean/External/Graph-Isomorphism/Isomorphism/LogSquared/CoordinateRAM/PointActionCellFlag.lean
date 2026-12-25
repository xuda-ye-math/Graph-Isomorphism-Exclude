module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionNativePairs

@[expose] public section

/-! # Read the extra-line test even when the original slot is compressed -/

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


variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)


abbrev IsLine (y : ChiefJob) (a : y.D.activeSlots) :=
  (Native.refined y.D y.covers y.main).rows a ≠ none

include h ha in
theorem lineFlag : Num Γ (fun b => bit (IsLine (y b) (a b))) := by
  let P := fun b => compress (y b).D (a b)
  apply cases_word (P := P) (compression (layers h) a ha)
  · apply (Num.const _ 0).congr
    intro z
    exact (bit_false (not_not.mpr
      ((Native.refined (y z.val).D (y z.val).covers (y z.val).main).keep _ z.property))).symm
  let e := @Subtype.val α (fun b => ¬P b)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have hh := h.pull e inc
  have hr := (orbitData (layers hh) (fun z => a (e z)) (ha.weaken inc)).1
  have hp := fun z => Physical.firstPlain (y (e z)).D (a (e z)) z.property
  apply (extraFlag (layers hh) _ hr (fun z => (y (e z)).main) hh.scale hp).congr
  intro z
  have ht := Physical.off_iff (y (e z)).D (y (e z)).covers (y (e z)).main (a (e z))
  exact congrArg bit (propext (not_not.symm.trans (not_congr ht.symm)))

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
