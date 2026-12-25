module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSelectUnits

@[expose] public section

/-! # Charge the scalar width one or read the old quotient dimension -/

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


def ReadsOldWidths : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    (∀ b, ¬IsLine (y b) (a b)) →
    Num Γ (fun b => LocalWidth (y b) (i b) (a b))

include h hi ha in
theorem activeWidth (read : ReadsOldWidths) :
    Num Γ (fun b => Radices (y b) (i b) (.inl (a b))) := by
  let P := fun b => IsLine (y b) (a b)
  apply cases_word (P := P) (lineFlag h a ha)
  · apply (Num.const _ 1).congr
    intro z
    exact (Tape.line_width (y z.val).D (y z.val).covers (y z.val).main (atRow (y z.val) (i z.val))
      (.inl (a z.val)) z.property).symm
  let e := @Subtype.val α (fun b => ¬P b)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  apply (read _ (h.pull e inc) _ (hi.reindex e) _ (ha.weaken inc) (fun z => z.property)).congr
  intro z
  exact (Tape.old_width (y (e z)).D (y (e z)).covers (y (e z)).main (atRow (y (e z)) (i (e z)))
    (a (e z)) (not_not.mp z.property)).symm

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
