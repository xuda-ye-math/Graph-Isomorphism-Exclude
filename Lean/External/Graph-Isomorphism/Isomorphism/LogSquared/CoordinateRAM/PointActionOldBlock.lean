module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOldSplit

@[expose] public section

/-! # Read the measured columns in both compression branches -/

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


abbrev localColumns (y : ChiefJob) (i : Index y) (a : y.D.activeSlots) :=
  (Tape.oldSplit y.D y.covers y.main i a).columns
variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)


abbrev oldEncode (y : ChiefJob) (a : y.D.activeSlots) (T : Physical.ActiveEnd y.D a) :=
  Spectral.encode y.D.scalarBasis (List.finRange (SlotFrame.extent y.D a))
    (LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis y.D a) T)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
include h hi ha in
theorem oldBlock :
    OldTape.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => SlotFrame.tensorBasis (y b).D (a b))
      (fun b => (localColumns (y b) (i b) (a b)).block) := by
  let P := fun b => compress (y b).D (a b)
  apply cases_word (P := P) (compression (layers h) a ha)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    apply Word.congr (oldBalanced (h.pull _ inc) (fun z => i (e z)) (hi.reindex e)
      (fun z => a (e z)) (ha.weaken inc) (fun z => z.property))
    intro z
    have eq := (Tape.oldSplit (y (e z)).D (y (e z)).covers (y (e z)).main
      (i (e z)) (a (e z))).block
    exact congrArg (oldEncode (y (e z)) (a (e z))) (eq.trans
      (Tape.compressed_projector (y (e z)).D (y (e z)).covers (y (e z)).main (i (e z)) (a (e z)) z.property)).symm
  let e := @Subtype.val α (fun b => ¬P b)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have d := h.pull e inc
  apply Word.congr (Spectral.Table.constOne (d.data.scalarBasis (fun z => (y (e z)).D))
    (oldLength d (fun z => a (e z)) (ha.weaken inc))
    (fun z => ⟨List.nodup_finRange _, List.mem_finRange⟩))
  intro z
  have eq := (Tape.oldSplit (y (e z)).D (y (e z)).covers (y (e z)).main
    (i (e z)) (a (e z))).block
  have he := congrArg (LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y (e z)).D (a (e z))))
    (eq.trans (Tape.whole_projector (y (e z)).D (y (e z)).covers (y (e z)).main (i (e z)) (a (e z)) z.property))
  exact congrArg (Spectral.encode (y (e z)).D.scalarBasis (List.finRange (SlotFrame.extent (y (e z)).D (a (e z))))) (he.trans (map_one (LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y (e z)).D (a (e z)))))).symm

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
