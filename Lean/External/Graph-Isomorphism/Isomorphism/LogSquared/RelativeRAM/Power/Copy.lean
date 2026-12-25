module

public import Isomorphism.LogSquared.RelativeRAM.Power.Fan

@[expose] public section

/-! # Lift a matrix to incidences with no further dialogue -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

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

open GI.RAM.First.Quartic
variable {y : α → Fiber} {n m : α → ℕ} {ρ : ∀ i, RightAction (y i).H (Fin (n i))}
    {σ : ∀ i, RightAction (y i).H (Fin (m i))}

theorem copy_grid (p : ∀ i, Layer (ρ i) (σ i)) (z : ∀ i, Cells (y i).H (m i))
    (s : Num Γ (fun i => (y i).s)) (hn : Num Γ n) (hm : Num Γ m)
    (h : LabelScheme.Parents Γ (fun i => (p i).parent))
    (w : Word Γ (fun i => Focus.grid (y i).D.base (z i))) :
    Word Γ (fun i => Focus.grid (y i).D.base (Star.leaves (p i) (z i))) := by
  let k := fun i : Σ i, Fin (n i) => n i.1
  have par := (h.liftFin n).liftFin k
  have a := par.atPoint (x := fun i => i.1.2) ((Num.finIndex Γ n).liftFin k)
  have b := par.atPoint (x := Sigma.snd) (Num.finIndex _ k)
  apply Focus.grid_word (R := fun i => (y i).D.base)
    (M := fun i => Star.leaves (p i) (z i)) hn
  exact Focus.grid_cell (Γ := (Γ.bindFin n).bindFin k)
    (R := fun i => (y i.1.1).D.base) (M := fun i => z i.1.1)
    ((s.liftFin n).liftFin k) ((hm.liftFin n).liftFin k) ((w.liftFin n).liftFin k)
    (fun i => (p i.1.1).parent i.1.2) (fun i => (p i.1.1).parent i.2) a b

theorem grid_bound (x : Fiber) {l V : ℕ} (c : Cells x.H l) (hl : l ≤ V)
    (small : SmallCells x.s c) : (Focus.grid x.D.base c).length ≤ extent x V ^ 12 := by
  have low : 2 ≤ extent x V := by unfold extent; omega
  have hs : x.s+1 ≤ extent x V := by unfold extent; omega
  apply Tables.Size.matrix low hs (x := l) (by unfold extent; omega)
  intro i j b hb
  change (c i j).map (GeneratorCoset.project _) = some b at hb
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
  change (a.generators.map _).length ≤ _
  rw [List.length_map]
  exact Size.up low ((small i j a ha).trans
    (Nat.pow_le_pow_left ((Nat.le_succ _).trans hs) 2)) (by decide)

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
