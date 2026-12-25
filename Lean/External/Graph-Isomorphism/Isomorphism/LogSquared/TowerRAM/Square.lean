module

public import Isomorphism.LogSquared.TowerRAM.Reading

@[expose] public section

/-! # Ordered orbit grid with all kernel generators restored -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Quartic.Large.Linear
open GI.LogSquared.Affine (Marker)
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect (Source Fields)

namespace Reading

variable {p : α → Sweep.Port} {u : α → ShortPerfect.Source} (k : Reading Γ p u)
include k

theorem square (render : Renders) (main : GI.CFSG) (e : ℕ)
    (s : ∀ i, (u i).Orbit → (u i).Orbit → Script)
    (v : ∀ i, (u i).Orbit → (u i).Orbit → (u i).N.Raw)
    (ok : ∀ i a b, Returned main e (p i) (u i) a b (s i a b) (v i a b)) :
    Plays Γ (fun i => ((u i).w.orbitPairs (u i).s.gamma).flatMap (fun z => s i z.1 z.2))
      (fun i => Batch.packed (fun a : (u i).Orbit => Batch.packed
        (fun b : (u i).Orbit => Solvable.reply (Jobs.cover (u i).N) (v i a b)))) := by
  apply Plays.square (l := s) (a := fun i a b => Solvable.reply (Jobs.cover (u i).N)
    (v i a b)) k.fields.count
  intro β Δ f r he a b ha hb
  exact (k.pull (Δ := Δ) f ⟨r,he⟩).cell render main e a b ha hb
    (v := fun i => v (f i) (a i) (b i)) (fun i => ok (f i) (a i) (b i))

end Reading

end GI.LogSquared.Wide.Wire.TowerPlay
end
