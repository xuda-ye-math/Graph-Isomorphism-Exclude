module

public import GIE.Directions.Slot

@[expose] public section

/-! # The table for one specified active position -/

noncomputable section
namespace GIE.Directions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical

open scoped Root
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.First.Labels
open GI.LogSquared GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.LogSquared.Coordinates.Native
open GIE.Positions
variable {α : Type} {Γ : Context α} {x : α → Root}

open GI.LogSquared.Alphabet
theorem table (h : Word Γ (fun i => (x i).packet))
    (r : ∀ i, (x i).Index) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => (x i).endRow
      ((component (x i) (named (x i) (r i))).restrictScalars (ZMod (x i).p))) := by
  let j := fun i => named (x i) (r i)
  let q := fun i => (x i).slotCover (j i)
  let _ : ∀ i, IsSimpleGroup (q i).denote := fun i => ((x i).slotIso (j i)).isSimpleGroup
  let _ : ∀ i, Group.IsPerfect (q i).denote := fun i =>
    Group.IsPerfect.ofSurjective (f := ((x i).slotIso (j i)).symm.toMonoidHom)
      ((x i).slotIso (j i)).symm.surjective
  have m := Root.slotInput (z := x) h j ⟨r,hr,fun _ => rfl⟩
  let P := fun i => (x i).isAlternating (r i)
  apply cases_word (P := P) (Seven.flag (QuotientChief.read (z := q) m))
  · let f := @Subtype.val α P
    let z := fun i : Subtype P => (x (f i)).alt (r (f i)) i.2
    have t : AlternatingRow.Access (Γ.reindex f) z := ⟨h.reindex f,hr.reindex f⟩
    apply Word.congr (embedded t)
    intro i
    rw [component,ordered,pick,dite_eq_left (show P i.1 from i.2)]
    rfl
  · let f := @Subtype.val α (fun i => ¬ P i)
    have H := Root.layers (z := fun i => x (f i)) (h.reindex f)
    apply Word.congr H.data.endOne
    intro i
    rw [component,ordered,pick,dite_eq_right (show ¬ P i.1 from i.2),map_one]
    rfl

end GIE.Directions
