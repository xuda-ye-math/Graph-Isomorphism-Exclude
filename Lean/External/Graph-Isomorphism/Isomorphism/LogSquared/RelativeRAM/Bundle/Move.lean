module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Link

@[expose] public section

/-! # Induced permutations on the orbit indices -/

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
def Moves (Γ : Formula.Context α) (b : α → Board) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g : ∀ i, (b (e i)).x.H) (a : ∀ i, (b (e i)).K),
      Scan.Table Δ (fun i => (b (e i)).x.D.base.action (g i)) →
      Word Δ (fun i => (b (e i)).key (a i)) →
      Word Δ (fun i => (b (e i)).key ((b (e i)).P.action.act (a i) (g i)⁻¹))

variable {b : α → Board}

theorem Moves.lift (m : Moves Γ b) (n : α → ℕ) :
    Moves (Γ.bindFin n) (fun i => b i.1) := by
  intro β Δ e r
  exact m (Δ := Δ) (e := Sigma.fst ∘ e) ⟨r.port ∘ some,fun j i => r.value (some j) i⟩

theorem Access.column (h : Access Γ b) (m : Moves Γ b)
    (g : ∀ i, (b i).x.H) (hg : Scan.Table Γ (fun i => (b i).x.D.base.action (g i))) :
    Scan.Table Γ (fun i => (b i).P.tableAction.toPerm (g i)) := by
  let n := fun i => (b i).count
  let z := fun i : Σ a, Fin (n a) => (b i.1).rep i.2
  have w := (h.lift n).rep Sigma.snd (Num.finIndex Γ n)
  have a := m (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun i => g i.1) (fun i => (z i).1) (Word.liftFin hg n) (key_of w)
  have r := ((h.action.table g hg).liftFin n)
  apply Scan.table h.count
  apply ((h.lift n).number (fun i =>
    ((b i.1).P.action.act (z i).1 (g i.1)⁻¹, (b i.1).ρ.toPerm (g i.1) (z i).2))
    (((Scan.Table.apply r (j := fun i => (z i).2) (row_of w))).put.append a)).congr
  intro i
  apply congrArg Fin.val
  rw [RightAction.toPerm_apply,RightAction.toPerm_apply,Board.number,← Star.Bundle.move]
  exact congrArg (fun j => (b i.1).P.tableAction.act j (g i.1)⁻¹) ((b i.1).read i.2)

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
