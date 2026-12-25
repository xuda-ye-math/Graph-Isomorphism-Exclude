module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Raw

@[expose] public section

/-! # Concatenating the factor generators in numeric order -/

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
theorem indices {k : α → ℕ} (hk : Num Γ k) (A : ∀ i, Finset (Fin (k i)))
    (w : Cover.Shown Γ (Selector.numbers ∘ k) A) :
    Archive.Visible Γ (fun _ => finCode)
      (fun i => (List.finRange (k i)).filter fun j => decide (j ∈ A i)) := by
  let l := fun i => List.finRange (k i)
  let n := fun i => (l i).length
  have r := range_list hk
  have t := r.entries.headField.congr (fun _ => field_zero _ _)
  have p := Selector.mem_number (Γ := Γ.bindFin n) (n := fun i => k i.1)
    (J := fun i => A i.1) (Word.liftFin w n) (fun i => (l i.1).get i.2) t
  exact r.filter (fun i j => decide (j ∈ A i))
    (p.congr fun _ => congrArg bit (propext decide_eq_true_iff).symm)

variable {v : α → Diagram}

theorem Raw.generators (h : Raw Γ v) (A : ∀ i, Finset (Fin (v i).k))
    (w : Cover.Shown Γ (fun i => Selector.numbers (v i).k) A) :
    PermList Γ (fun i => ((v i).F.generators (A i)).map (v i).x.D.base.action) := by
  let l := fun i => (List.finRange (v i).k).filter (fun j => decide (j ∈ A i))
  let n := fun i => (l i).length
  have r := indices h.factors.degree A w
  have t := h.gens (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun i => (l i.1).get i.2) (r.entries.headField.congr (fun _ => field_zero _ _))
  apply Word.congr (Atom.Probe.collect (l := l)
    (fun i a => ((v i).F.gens a).map (v i).x.D.base.action) r.count t)
  intro i
  simp only [Star.Flags.Parts.generators,List.map_flatMap,l]

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
