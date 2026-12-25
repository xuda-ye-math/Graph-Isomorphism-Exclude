module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossOutcome

@[expose] public section

/-! # Accessing the graded projection at a specified parent position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
structure Visible (Γ : Formula.Context α) (z : α → Cross) : Prop where
  entry : Entry Γ (fun i => (z i).v) (fun i => (z i).sites.rows)
  loaded : Loaded Γ (v := fun i => (z i).v) (fun i => (z i).sites.rows)
    (fun i => (z i).model) (fun i => (z i).b)
  funds : Allowance Γ (fun i => (z i).r) (fun i => (z i).W)

variable {z : α → Cross}
namespace Visible
variable (h : Visible Γ z)
include h


theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (k : Inclusion Γ Δ e) :
    Visible Δ (z ∘ e) :=
  ⟨h.entry.pull k,h.loaded.pull k,h.funds.pull k⟩

theorem lift (n : α → ℕ) : Visible (Γ.bindFin n) (fun i => z i.1) :=
  h.pull ⟨some,fun _ _ => rfl⟩

variable {j : ∀ i, (z i).I} (hj : Num Γ (fun i => Roster.rank (z i).sites (j i)))
include hj

theorem parts : Decomposition.Visible Γ (fun i => (z i).localAt (j i)) (fun i => (z i).W) := by
  let k := fun i => Roster.position (z i).sites (j i)
  have e : j = fun i => (z i).sites.rows.get (k i) := funext fun _ => (Roster.retrieve _ _).symm
  rw [e]
  exact ⟨h.loaded.imageAt (j := k) hj h.entry.toData h.funds,h.funds⟩

theorem projected (x : ∀ i, (z i).v.H) (hx : Scan.Table Γ (fun i => (z i).v.act (x i))) :
    Label Γ (a := fun i => ((z i).localAt (j i)).space)
      (fun i => (z i).projection (j i) (x i)) := by
  let k := fun i => Roster.position (z i).sites (j i)
  have e : j = fun i => (z i).sites.rows.get (k i) := funext fun _ => (Roster.retrieve _ _).symm
  rw [e]
  exact h.loaded.imageLabel (j := k) hj h.entry.toData h.funds x hx

end Visible
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
