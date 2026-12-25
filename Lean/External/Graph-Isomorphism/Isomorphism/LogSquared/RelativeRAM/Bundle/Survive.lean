module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Test

@[expose] public section

/-! # Filtering the original names and undoing the retained numbering -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags
namespace Family
variable (z : Problem) (t : RelativeFactorPlay.Request z)
abbrev act := (Work.part z t).action
abbrev parts := Factors.family (Work.seed z t)
abbrev live := Factors.live (act z t) (parts z t)
abbrev index := Fin (live z t).length
abbrev old := Factors.name (act z t) (parts z t)
abbrev action := Factors.action (act z t) (parts z t)
end Family

variable {p : α → Problem} {y : ∀ i, RelativeFactorPlay.Request (p i)}
    (h : RelativeFactorPlay.Data Γ p y)
include h

theorem survivors :
    Archive.Visible Γ (fun _ => finCode) (fun i => Family.live (p i) (y i)) := by
  let k := fun i => (Work.seed (p i) (y i)).reps.length
  let l := fun i => List.finRange (k i)
  let n := fun i => (l i).length
  have w := range_list (original_count h)
  have s := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have a := conjugate_list s (fun i => (l i.1).get i.2)
    (w.entries.headField.congr fun _ => field_zero _ _)
  have q := detects (row_action s)
    (fun i => Factors.lists (Work.seed (p i.1) (y i.1)) ((l i.1).get i.2)) a
  exact w.filter (fun i j => decide ((((Family.parts (p i) (y i)).gens j).all
    fun g => decide ((Family.act (p i) (y i)).toPerm g = 1)) ≠ true))
    (q.congr fun _ => congrArg bit (propext decide_eq_true_iff).symm)

theorem former (a : ∀ i, Family.index (p i) (y i)) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => (Family.old (p i) (y i) (a i)).val) :=
  ((survivors h).get a ha).headField.congr fun _ => field_zero _ _

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
