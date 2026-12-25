module

public import Isomorphism.LogSquared.FrameRAM.ImageRestrict

@[expose] public section

/-! # Supply intersections on every subgroup of the actual image through the padded action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.LogSquared.Positions GI.Faithful GI.RAM.ShortRead
open scoped _root_.Classical

namespace Sheet

open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {b : Sheet} (x : b.Mark) {p : b.node.Model} (R : Model.Room p)

abbrev padded := (b.node.pad b.B).comp (image x).subtype

theorem padded_inj : Function.Injective (padded x) :=
  (b.node.pad_injective b.B).comp (image x).subtype_injective

theorem allowed (g : image x) : padded x g ∈ R.host := by
  obtain ⟨y,rfl⟩ := onto x g
  have h := R.closed b.B _ (R.contains y.val.val)
  rw [Model.clip_eq] at h
  exact h

def imageMeet {J : Type} [Group J] (u : J →* image x) (hu : Function.Injective u) :=
  R.solve ((padded x).comp u) ((padded_inj x).comp hu) (fun g => allowed x R (u g))

variable {b : α → Sheet} {x : ∀ i, (b i).Mark} {p : ∀ i, (b i).node.Model}
    {R : ∀ i, Model.Room (p i)}

theorem imageService (h : Model.Ready Γ R) {J : α → Type} [∀ i, Group (J i)]
    (u : ∀ i, J i →* image (x i)) (hu : ∀ i, Function.Injective (u i)) :
    PrefixRead.Service Γ (fun i => (numbering (p i) (x i)).act.comp (u i))
      (fun i => imageMeet (x i) (R i) (u i) (hu i)) := by
  exact h (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ (J := J)
    (fun i => (padded (x i)).comp (u i)) (fun i => (padded_inj (x i)).comp (hu i))
    (fun i g => allowed (x i) (R i) (u i g))

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
