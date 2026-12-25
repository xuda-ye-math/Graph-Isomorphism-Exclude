module

public import Isomorphism.LogSquared.FrameRAM.StackView

@[expose] public section

/-! # Read the exact normalized action on each coordinate basis vector -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks

namespace Call
variable {a : α → Call}

variable (h : View Γ a)
include h

theorem View.normal {β : Type} {Δ : Formula.Context β} {u : β → α}
    (inc : Inclusion Γ Δ u) (g : ∀ i, (a (u i)).G)
    (hg : Scan.Table Δ (fun i => (a (u i)).act (g i))) :
    MatrixRead Δ (fun i => (a (u i)).b)
      (fun i => (Ordinary.normalize (a (u i)).ρ).act (g i)) := by
  intro γ Ω v sub j l hj hl
  have z : Inclusion Γ Ω (u ∘ v) := ⟨sub.port ∘ inc.port,fun k i =>
    (sub.value (inc.port k) i).trans (inc.value k (v i))⟩
  have one : Scan.Table Ω (fun i => (a (u (v i))).act 1) :=
    (Scan.Table.identity (h.degree.weaken z)).congr fun i => by simp
  exact ColumnRows.normalize (h.field.weaken z) (fun i => (a (u (v i))).ρ)
    (fun i => g (v i)) j l (h.motion z (fun _ => 1) j j one hj hj)
    (h.motion z (fun i => g (v i)) j l (hg.weaken sub) hj hl)

end Call
end Stacks

end GI.LogSquared.FrameRAM
end
