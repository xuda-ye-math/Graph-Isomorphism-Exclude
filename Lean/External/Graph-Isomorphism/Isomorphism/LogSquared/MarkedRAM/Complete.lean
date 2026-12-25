module

public import Isomorphism.LogSquared.TowerRAM.Pair
public import Isomorphism.LogSquared.MarkedRAM.Play

@[expose] public section

/-! # From the external comparison to the final marked chart -/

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

abbrev marked (main : GI.CFSG) (x : ShortPerfect.Source) (v : x.Grid)
    (y : GI.Tables.Answer x.top.range) : MarkedChart.Source := ⟨x, main, v, y⟩

set_option maxHeartbeats 950000 in
theorem complete (render : Renders) (main : GI.CFSG) (e : ℕ)
    (v : ∀ i, (u i).Grid) (s : α → Script)
    (y : ∀ i, GI.Tables.Answer (u i).top.range)
    (ok : ∀ i, Panel.Result (p i) (u i) (v i) (k.eq i) main e (s i) (y i))
    (c : ∀ i, (marked main (u i) (v i) (y i)).ChartAnswer) :
    Plays Γ (fun i => s i ++ (marked main (u i) (v i) (y i)).lastLog (c i))
      (fun i => (marked main (u i) (v i) (y i)).lastWord (c i)) := by
  let z := fun i => marked main (u i) (v i) (y i)
  apply Plays.bind (r := fun i => (z i).lastLog (c i)) (k.pair render main e v s y ok)
  intro β f hp
  obtain ⟨M,V⟩ := GI.RAM.Quartic.Aligned.Common.Fields.split
    (w := fun i => (u (f i)).packed (v (f i)))
    (tail := fun i => (z (f i)).topAnswer) hp
  have h : MarkedChart.Fields (Γ.reindex f) (fun i => z (f i)) :=
    ⟨k.fields.pull f id (fun _ _ => rfl)⟩
  exact h.play_second ⟨main,k.scale.reindex f,k.degree.reindex f⟩
    (M.congr (fun i => Perfect.matrix_packed _ (v (f i)))) V (fun i => c (f i))

end Reading

end GI.LogSquared.Wide.Wire.TowerPlay
end
