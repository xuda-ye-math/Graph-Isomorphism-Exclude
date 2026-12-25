module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Matrix
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Point
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Digits
public import GIMachine.Quartic.Affine.Spectral.Index

@[expose] public section

/-!
# Physical observations of a route through active slots

An output position is addressed in the active row order. It exposes
its source in the same order and a letter of the original group in
the faithful numbering. The interface remains valid under binders
that introduce row and generator indices.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Independent

def RouteData {α : Type} (Γ : Context α) {d : α → ℕ}
    (z : ∀ i, Point (d i)) (w : ∀ i, Route (z i).C.activePerm) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ a : ∀ i, (z (e i)).C.activeSlots, Spectral.At Δ (fun i => (z (e i)).C.activeRows) a →
    Spectral.At Δ (fun i => (z (e i)).C.activeRows) (fun i => (w (e i)).source (a i)) ∧
      Scan.Table Δ (fun i => (z (e i)).u ((w (e i)).letter (a i)))

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    {w : ∀ i, Route (z i).C.activePerm}

namespace RouteData

theorem weaken (h : RouteData Γ z w) {β : Type} {Δ : Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) :
    RouteData Δ (fun i => z (e i)) (fun i => w (e i)) := by
  intro γ Ω f j a ha
  exact h (e ∘ f) ⟨j.port ∘ inc.port, fun k i =>
    (j.value (inc.port k) i).trans (inc.value k (f i))⟩ a ha

theorem read (h : RouteData Γ z w) (a : ∀ i, (z i).C.activeSlots)
    (ha : Spectral.At Γ (fun i => (z i).C.activeRows) a) :
    Spectral.At Γ (fun i => (z i).C.activeRows) (fun i => (w i).source (a i)) ∧
      Scan.Table Γ (fun i => (z i).u ((w i).letter (a i))) :=
  h id ⟨id,fun _ _ => rfl⟩ a ha

end RouteData

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
