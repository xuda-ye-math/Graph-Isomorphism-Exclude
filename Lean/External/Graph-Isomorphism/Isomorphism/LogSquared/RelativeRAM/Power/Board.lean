module

public import Isomorphism.LogSquared.RelativeRAM.Power.Project

@[expose] public section

/-! # Testing candidate outer permutations against the occupied cells -/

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
structure Board where
  x : Fiber
  t : Grid x.H

namespace Board
variable (b : Board)
abbrev n := b.t.rows
abbrev Point := Fin b.n
abbrev U := Perm b.n
abbrev Match := b.t.Assignment
abbrev edge (g : b.U) := ∀ j, b.t.edge j (g⁻¹ j) = true

end Board

structure ScanGrid (Γ : Formula.Context α) (b : α → Board) : Prop where
  size : Num Γ (fun i => (b i).x.s)
  count : Num Γ (fun i => (b i).n)
  cell : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ u v : ∀ i, (b (e i)).Point, Num Δ (fun i => (u i).val) → Num Δ (fun i => (v i).val) →
      Word Δ (fun i => (b (e i)).x.reply ((b (e i)).t.cell (u i) (v i)))

namespace ScanGrid
variable {b : α → Board} (h : ScanGrid Γ b)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    ScanGrid Δ (fun i => b (e i)) where
  size := h.size.weaken inc
  count := h.count.weaken inc
  cell := fun {_ _ f} sub => h.cell (e := e ∘ f) ⟨sub.port ∘ inc.port,
    fun k i => (sub.value _ i).trans (inc.value k (f i))⟩

theorem test (g : ∀ i, (b i).U) (hg : Scan.Table Γ g) :
    Num Γ (fun i => bit ((b i).edge (g i))) := by
  let n := fun i => (b i).n
  apply First.Quartic.LabelScheme.bit_forall (q := fun i j =>
    (b i).t.edge j ((g i)⁻¹ j) = true) h.count
  have p := Num.finIndex Γ n
  have k := ((hg.inv h.count).liftFin n).apply (j := Sigma.snd) p
  have c := h.cell (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    Sigma.snd (fun t => (g t.1)⁻¹ t.2) p k
  apply (bit_not (RelativeRun.empty (x := fun t => (b t.1).x) _ c)).congr
  intro i
  unfold Grid.edge
  cases (b i.1).t.cell i.2 ((g i.1)⁻¹ i.2) <;> simp

end ScanGrid

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
