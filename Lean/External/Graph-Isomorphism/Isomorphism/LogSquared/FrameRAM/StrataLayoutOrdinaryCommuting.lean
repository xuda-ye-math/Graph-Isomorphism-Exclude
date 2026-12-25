module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCommutesRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupIndex
public import GIReduce.LogSquared.Positions.TreeDualImageBudget

@[expose] public section

/-! # Pass to actions commuting pointwise with every kernel operator -/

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
namespace Ordinary

variable {s : Session} (t : Ordinary s)

structure Commuting : Prop where
  reduced : t.Reduced
  exact_lifts : ∀ g k, k ∈ s.f.ker → Discrepancy.Exact t.ρ g k

theorem on_batch (h : t.Reduced) (l : Seeds (t.commuting h)) (g : s.G) :
    (t.translate (t.commuting h) l g).Commuting :=
  ⟨fun a ha => h a.val ha,
    fun x y hy => (commuting_iff s.f s.δ t.ρ s.layer h x.val).mp x.property y.val hy⟩

abbrev subtotal := 2 * s.M^2 * t.work

theorem expense_batches : s.M * t.subtotal ≤ t.price := by
  unfold subtotal price
  rw [pow_succ _ 2]
  exact le_of_eq (by ac_rfl)

def CommutingCases : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {v : β → Session} {a : ∀ i, Ordinary (v i)},
    Read Δ a → (∀ i, (a i).Commuting) → Session.Bill Δ v (fun i => (a i).subtotal)
      (fun i => (a i).hit)

theorem reducedCases (go : CommutingCases) : ReducedCases := by
  intro α Γ s d r h
  let K := fun i => (d i).commuting (h i)
  refine r.src.batches K (r.commutes h) (fun i => (d i).index_bound (h i))
    (m := fun i => (d i).subtotal) (fun i => space_closed (d i).ρ (d i).x.U (d i).y.U)
      (fun i => (d i).expense_batches) ?_
  intro β Δ e inc z g hg v
  have u := (r.pull inc).translate (fun i => K (e i)) z g hg v
  have a := go u (fun i => (d (e i)).on_batch (h (e i)) (z i) (g i))
  exact (a.widen (fun _ => le_rfl)).change
    (fun i => (d (e i)).translated (K (e i)) (z i) (g i))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
