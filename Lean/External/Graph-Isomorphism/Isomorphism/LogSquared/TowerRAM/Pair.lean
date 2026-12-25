module

public import Isomorphism.LogSquared.TowerRAM.Compare

@[expose] public section

/-! # Keeping the restored matrix while playing its top comparison -/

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

theorem pair (render : Renders) (main : GI.CFSG) (e : ℕ)
    (v : ∀ i, (u i).Grid) (s : α → Script)
    (y : ∀ i, GI.Tables.Answer (u i).top.range)
    (ok : ∀ i, Panel.Result (p i) (u i) (v i) (k.eq i) main e (s i) (y i)) :
    Plays Γ s (fun i => Panel.pair (u i) (v i) (y i)) := by
  choose l r hv cells seen order using ok
  have grid := k.square render main e l v cells
  have run := grid.bind (r := r) (v := fun i => Panel.pair (u i) (v i) (y i)) (by
    intro β f M
    have q := k.pull (Δ := Γ.reindex f) f ⟨id,fun _ _ => rfl⟩
    have c := q.compare (fun i => v (f i)) M (fun i => hv (f i))
      (s := fun i => r (f i)) (y := fun i => y (f i)) (fun i => seen (f i))
    exact c.finish fun g w =>
      (GI.RAM.Quartic.Aligned.Common.Fields.frame_word (M.reindex g)).append w)
  exact run.congr (fun i => (order i).symm) (fun _ => rfl)

end Reading

end GI.LogSquared.Wide.Wire.TowerPlay
end
