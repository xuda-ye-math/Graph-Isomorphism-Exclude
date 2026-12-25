module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Equality

@[expose] public section

/-! # Action on a factor name and its distinguished slot -/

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
section
variable {G : Type} [Group G] {k : ℕ}

theorem moved_member (τ : RightAction G (Fin k)) (I : Finset (Fin k)) (x : Fin k) (g : G) :
    τ.act x g ∈ I ↔ x ∈ (Subset.action τ).act I g⁻¹ := by
  constructor
  · intro h
    simpa using Subset.act_mem τ h g⁻¹
  intro h
  simpa using Subset.act_mem τ h g

end

variable {H : α → Type} [∀ i, Group (H i)] {s d k j : α → ℕ}
    {R : ∀ i, Numbered (d i) (s i) (H i)}
    {τ : ∀ i, RightAction (H i) (Fin (k i))}

theorem name_move (h : LabelScheme.Actions Γ R τ) (g : ∀ i, H i)
    (a : ∀ i, Name (k i) (j i)) (hg : Scan.Table Γ (fun i => (R i).action (g i)))
    (w : Word Γ (fun i => nameCode (a i))) :
    Word Γ (fun i => nameCode ((nameAction (τ i) (j i)).act (a i) (g i)⁻¹)) := by
  apply make_name (j := j) h.degree (fun i => (nameAction (τ i) (j i)).act (a i) (g i)⁻¹)
  have m := (h.liftFin k).move (fun i => g i.1) (Word.liftFin hg k) Sigma.snd (Num.finIndex Γ k)
  apply (Selector.mem_number (Γ := Γ.bindFin k) (n := fun i => k i.1)
    (J := fun i => (a i.1).val) (Word.liftFin w k)
    (fun i => (τ i.1).act i.2 (g i.1)) m).congr
  intro i
  exact congrArg bit (propext (moved_member _ _ _ _))

theorem mark_move (h : LabelScheme.Actions Γ R τ) (g : ∀ i, H i)
    (a : ∀ i, Mark (k i) (j i)) (hg : Scan.Table Γ (fun i => (R i).action (g i)))
    (w : Word Γ (fun i => markCode (a i))) :
    Word Γ (fun i => markCode ((markAction (τ i) (j i)).act (a i) (g i)⁻¹)) := by
  have u := name_move h g (fun i => upper (a i)) hg (pair_name (a := fun i => (a i).val) w)
  have s := (h.table g hg).apply (j := fun i => slot (a i))
    (pair_slot (a := fun i => (a i).val) w)
  exact ((s.congr (fun i => congrArg Fin.val ((τ i).toPerm_apply (g i) (slot (a i))))).put.append u)

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
