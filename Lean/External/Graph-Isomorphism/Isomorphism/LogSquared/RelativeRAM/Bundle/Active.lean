module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Permutation

@[expose] public section

/-! # Paired generator columns for the action on surviving factors -/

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
theorem left_action {G : α → Type} [∀ i, Group (G i)] {s d n : α → ℕ}
    {R : ∀ i, Numbered (d i) (s i) (G i)} {ρ : ∀ i, RightAction (G i) (Fin (n i))}
    (u : LabelScheme.Actions Γ R ρ) :
    PermList Γ (fun i => (R i).gens.map (R i).action) := by
  let l := fun i => (R i).gens.map ((R i).action.prod (ρ i).toPerm)
  have r : Scan.Batch Γ l := u.columns
  apply Word.congr (First.Direct.Extension.left u.size u.degree r)
  intro i
  simp only [l,List.map_map,Function.comp_def,MonoidHom.prod_apply]

variable {p : α → Problem} {y : ∀ i, RelativeFactorPlay.Request (p i)}
    (h : RelativeFactorPlay.Data Γ p y)
include h

theorem factor_action :
    LabelScheme.Actions Γ (fun i => (Work.localScope (p i) (y i)).base)
      (fun i => Family.action (p i) (y i)) := by
  let R := fun i => (Work.localScope (p i) (y i)).base
  let xs := fun i => (R i).gens
  let n := fun i => (xs i).length
  have a : PermList Γ (fun i => (xs i).map (R i).action) := left_action (row_action h)
  have c := (survivors h).count
  refine ⟨h.size,c,?_⟩
  apply First.Direct.Extension.paired xs (fun i => (R i).action)
    (fun i => (Family.action (p i) (y i)).toPerm) h.size c a
  have hn := Atom.Probe.count (l := xs) (f := fun i => ⇑(R i).action) a
  apply Atom.Probe.mapTables _ hn
  have s := h.pull (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  exact column_index s (fun i => (xs i.1).get i.2)
    (Atom.Probe.entries (l := xs) (f := fun i => ⇑(R i).action) a h.size)

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
