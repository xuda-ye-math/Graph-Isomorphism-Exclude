module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOldBalanced

@[expose] public section

/-! # Choose a section of the old slot quotient before testing for extra lines -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (r : Physical.Row C c main)
open Module GI.Vector.Coordinates GI.Vector.Affine.Frame Native.Physical


open FourthPower
open scoped _root_.Classical

variable (i : C.activeSlots)

abbrev before := oldColumns C c main (label C c main r) i

theorem old_compressed (hc : compress C i) :
    PreservesQuotient (before C c main r i).q (retainedBlock C c main r i hc) :=
  PreservesQuotient.four ((simpleSlots C).pieces i) (keys C c main r i)
    (oneFactor C c main r i hc) (fun k => (retainedProjector C c main r i hc k).choose_spec.2)

theorem old_whole (hn : ¬compress C i) :
    PreservesQuotient (before C c main r i).q 1 := by
  have h := PreservesQuotient.four ((simpleSlots C).pieces i) (keys C c main r i)
    (fun _ => LinearMap.id) (fun _ =>
      ⟨fun _ => rfl,fun v hv => (((simpleSlots C).optional i).no hn _ v).mp hv⟩)
  rw [PreservesQuotient.balanced,TensorProduct.map_id,TensorProduct.map_id] at h
  exact h

def oldSplit : (before C c main r i).Split :=
  if hc : compress C i then
    ⟨retainedBlock C c main r i hc, (old_compressed C c main r i hc).1,
      (old_compressed C c main r i hc).2⟩
  else
    ⟨1, (old_whole C c main r i hc).1, (old_whole C c main r i hc).2⟩

theorem compressed_projector (hc : compress C i) :
    (oldSplit C c main r i).projector = retainedBlock C c main r i hc := by
  simp only [oldSplit,dite_eq_left hc]

theorem whole_projector (hn : ¬compress C i) :
    (oldSplit C c main r i).projector = 1 := by
  simp only [oldSplit,dite_eq_right hn]

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
