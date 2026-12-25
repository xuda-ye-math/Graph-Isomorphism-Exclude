module

public import Isomorphism.LogSquared.FrameRAM.ImageProject

@[expose] public section

/-! # Retain an intersection algorithm for every subgroup in a deletion-stable ambient group -/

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
namespace Model
variable {v : Node}

structure Room (p : v.Model) where
  host : Subgroup v.Universe
  contains : ∀ g, v.v.q.incl g ∈ host
  closed : ∀ B, ∀ g ∈ host, clip (v := v) B g ∈ host
  solve : ∀ {J : Type} [Group J] (u : J →* v.Universe), Function.Injective u →
    (∀ g, u g ∈ host) → ∀ y : Pair J, y.Reply

variable {p : v.Model} (R : Room p)

def Room.meets : v.Meets :=
  fun u hu => R.solve (v.v.q.incl.comp u) (v.v.q.injective.comp hu)
    (fun g => R.contains (u g))

def Ready (Γ : Formula.Context α) {a : α → Node} {p : ∀ i, (a i).Model}
    (R : ∀ i, Room (p i)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ {J : β → Type} [∀ i, Group (J i)] (u : ∀ i, J i →* (a (e i)).Universe)
    (hu : ∀ i, Function.Injective (u i)) (sub : ∀ i g, u i g ∈ (R (e i)).host),
    PrefixRead.Service Δ (fun i => (p (e i)).perm.comp (u i))
      (fun i => (R (e i)).solve (u i) (hu i) (sub i))

variable {p : ∀ i, (a i).Model} {R : ∀ i, Room (p i)}

theorem Ready.pull (h : Ready Γ R) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Ready Δ (a := a ∘ e) (p := fun i => p (e i))
      (fun i => R (e i)) := by
  intro γ Ω f j
  exact h (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

theorem Ready.meets (h : Ready Γ R) :
    Intersections Γ (a := a) (fun i => (R i).meets) := by
  intro β Δ e inc J _ u hu
  have he : (fun i => (a (e i)).act.comp (u i)) =
      (fun i => (p (e i)).perm.comp ((a (e i)).v.q.incl.comp (u i))) :=
    funext fun i => MonoidHom.ext fun g => ((p (e i)).agrees (u i g)).symm
  rw [he]
  exact h inc (J := J) _ (fun i => (a (e i)).v.q.injective.comp (hu i))
    (fun i g => (R (e i)).contains (u i g))

end Model

end Node

end GI.LogSquared.FrameRAM
end
