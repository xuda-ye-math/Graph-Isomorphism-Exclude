module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupLoop

@[expose] public section

/-! # Sum a descending pass by the increments of a monotone potential -/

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
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open Blocks.Sections
namespace Session
theorem reverse_sum (charge scale : ℕ → ℕ)
    (step : ∀ j, charge j + scale j ≤ scale (j+1)) (n : ℕ) :
    ((List.finRange n).map (fun j => charge (n-(j.val+1)))).sum ≤ scale n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,Fin.val_zero,Fin.val_succ,Nat.add_sub_add_right,Nat.sub_zero]
    exact (Nat.add_le_add_left ih _).trans (step n)
variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {N : α → ℕ}
    (k : Read Γ s) (hn : Num Γ N) (A : ∀ i, ℕ → Set (s i).G)
    (charge scale : α → ℕ → ℕ) (init : ∀ i, A i (N i) = Set.univ)
include k hn init

theorem Read.reverse
    (bound : ∀ i j, charge i j + scale i j ≤ scale i (j+1))
    (next : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : β → ℕ, Num Δ j →
        Session.Bill Δ (s ∘ e) (fun _ => 0) (fun i => A (e i) (j i+1)) →
        Session.Bill Δ (s ∘ e) (fun i => charge (e i) (j i)) (fun i => A (e i) (j i))) :
    Bill Γ s (fun i => scale i (N i)) (fun i => A i 0) := by
  let U := fun i j => A i (N i - j)
  let cost := fun i (j : Fin (N i)) => charge i (N i - (j.val+1))
  refine ((k.loop hn U cost init ?_).widen (fun i => reverse_sum _ _ (bound i) _)).change ?_
  · intro β Δ e inc j hj r
    let m := fun i => N (e i) - ((j i).val+1)
    apply next inc m ((hn.weaken inc).sub (hj.add (Num.const Δ 1)))
    apply r.change
    intro i
    have z : N (e i) - (j i).val = m i + 1 := by
      unfold m
      have := (j i).isLt
      omega
    exact congrArg (A (e i)) z
  intro i
  exact congrArg (A i) (Nat.sub_self _)
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
