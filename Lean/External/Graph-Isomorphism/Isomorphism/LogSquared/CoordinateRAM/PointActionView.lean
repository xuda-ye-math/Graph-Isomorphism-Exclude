module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionNative

@[expose] public section

/-! # Use projected motion and row indices uniformly under context extensions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
open GI.Tables
open RosterRead

def AmbientView (Γ : Formula.Context α) (x : α → PointBoard)
    (g : ∀ i, (x i).A.ambient) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    AmbientData Δ (fun i => x (e i)) (fun i => g (e i))

variable {g : ∀ i, (x i).A.ambient}

theorem AmbientView.read (h : AmbientView Γ x g) : AmbientData Γ x g :=
  h (e := id) ⟨id,fun _ _ => rfl⟩

theorem AmbientView.pull (h : AmbientView Γ x g) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) :
    AmbientView Δ (fun i => x (e i)) (fun i => g (e i)) := by
  intro γ Θ f j
  exact h (e := e ∘ f) ⟨j.port ∘ inc.port,fun i z =>
    (j.value (inc.port i) z).trans (inc.value i (f z))⟩

theorem CoverTests.projectedView (h : CoverTests Γ x)
    (u : ∀ i, (x i).D.lifted.ambient) (hu : Scan.Table Γ (fun i => (x i).fullAction (u i))) :
    AmbientView Γ x (fun i => (x i).D.projection (u i)) := by
  intro β Δ e inc
  exact (h.pull inc).decode (fun i => u (e i)) (hu.weaken inc)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
