module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Seed

@[expose] public section

/-! # Detecting the factors visible in the row action -/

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
theorem identity_test {n : α → ℕ} (hn : Num Γ n) {g : ∀ i, Perm (n i)}
    (t : Scan.Table Γ g) : Num Γ (fun i => bit (g i = 1)) := by
  have r := (Word.liftFin t n)
  have q := First.Direct.Mask.equal (Γ := Γ.bindFin n)
    (x := fun i => g i.1 i.2) (y := Sigma.snd)
    (Scan.Table.apply r (j := Sigma.snd) (Num.finIndex Γ n)) (Num.finIndex Γ n)
  apply (LabelScheme.bit_forall hn (q := fun i j => g i j = j) q).congr
  intro i
  exact congrArg bit (propext ⟨fun h => Equiv.ext h,fun h j => by rw [h]; rfl⟩)

variable {G : α → Type} [∀ i, Group (G i)] {n d s : α → ℕ}
    {R : ∀ i, Numbered (d i) (s i) (G i)}
    {ρ : ∀ i, RightAction (G i) (Fin (n i))}

theorem detects (h : LabelScheme.Actions Γ R ρ)
    (l : ∀ i, List (G i)) (hl : PermList Γ (fun i => (l i).map (R i).action)) :
    Num Γ (fun i => bit (((l i).all fun g => decide ((ρ i).toPerm g = 1)) ≠ true)) := by
  let m := fun i => (l i).length
  have a := h.transfer l hl
  have t := Atom.Probe.entries (l := l) (f := fun i => ⇑(ρ i).toPerm) a h.degree
  have b := every (l := l) (p := fun i g => (ρ i).toPerm g = 1)
    (a.count.congr fun _ => List.length_map _) (identity_test (h.degree.liftFin m) t)
  apply (bit_not b).congr
  intro i
  simp only [ne_eq,List.all_eq_true,decide_eq_true_eq]

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
