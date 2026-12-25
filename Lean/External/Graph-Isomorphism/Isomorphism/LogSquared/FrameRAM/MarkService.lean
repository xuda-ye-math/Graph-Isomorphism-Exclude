module

public import Isomorphism.LogSquared.FrameRAM.MarkFold

@[expose] public section

/-! # Expose intersections uniformly for all embedded row groups -/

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

open Coupling GI.LogSquared.Wide.Wire.CoordinatePlay

def Meets (v : Node) :=
  ∀ {J : Type} [Group J] (u : J →* v.H), Function.Injective u → ∀ y : Pair J, y.Reply

variable {f : ∀ i, (a i).Meets}

def Intersections (Γ : Formula.Context α) {a : α → Node} (f : ∀ i, (a i).Meets) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ {J : β → Type} [∀ i, Group (J i)] (u : ∀ i, J i →* (a (e i)).H)
    (hu : ∀ i, Function.Injective (u i)),
    PrefixRead.Service Δ (fun i => (a (e i)).act.comp (u i))
      (fun i => f (e i) (u i) (hu i))

theorem Intersections.pull (h : Intersections Γ f)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Intersections Δ (a := a ∘ e) (fun i => f (e i)) := by
  intro γ Ω j k
  exact h (e := e ∘ j) ⟨k.port ∘ inc.port,fun r i =>
    (k.value (inc.port r) i).trans (inc.value r (j i))⟩

def Meets.onCurrent {v : Node} (m : v.Meets) (c : GeneratorCoset v.H) : (v.current c).Meets :=
  fun u hu => m ((v.ambient c).subtype.comp u) ((v.ambient c).subtype_injective.comp hu)

theorem Intersections.current (h : Intersections Γ f) (c : ∀ i, GeneratorCoset (a i).H) :
    Intersections Γ (a := fun i => (a i).current (c i)) (fun i => Meets.onCurrent (f i) (c i)) := by
  intro β Δ e inc J _ u hu
  exact h inc (J := J) (fun i => ((a (e i)).ambient (c (e i))).subtype.comp (u i))
    (fun i => ((a (e i)).ambient (c (e i))).subtype_injective.comp (hu i))

end Node

end GI.LogSquared.FrameRAM
end
