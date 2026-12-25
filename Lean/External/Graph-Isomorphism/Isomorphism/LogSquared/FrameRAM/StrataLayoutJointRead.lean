module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJointSeeds

@[expose] public section

/-! # A common product is observed through old and new permutations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
namespace Junction
variable {α : Type} {Γ : Formula.Context α} {b : α → Junction}

structure Read (Γ : Formula.Context α) (b : α → Junction) : Prop where
  board : Board.AssemblyRead Γ (fun i => (b i).q)
  degree : Num Γ (fun i => (b i).n)
  seeds : PermList Γ (fun i => (b i).seeds.map (b i).action)
  mate : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ i, (b (e i)).S, Scan.Table Δ (fun i => (b (e i)).action (x i)) →
      Board.Labelled Δ (q := fun i => (b (e i)).q) (fun i => (b (e i)).mate (x i))

namespace Read
variable (h : Read Γ b)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (k : Inclusion Γ Δ e) :
    Read Δ (fun i => b (e i)) := by
  refine ⟨h.board.pull k,h.degree.weaken k,Word.weaken h.seeds k,?_⟩
  intro γ Ξ f r
  exact h.mate (Loaded.extend k r)

theorem lift (n : α → ℕ) : Read (Γ.bindFin n) (fun z => b z.1) :=
  h.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem terms : Num Γ (fun i => (b i).q.degree) := h.board.order.degree

theorem total : Num Γ (fun i => (b i).degree) := h.degree.add h.terms

end Read
end Junction
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
