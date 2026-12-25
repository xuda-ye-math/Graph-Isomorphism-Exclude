module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryInterval
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryRankLoop
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryFinish
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySeriesRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupReverse

@[expose] public section

/-! # One sweep over the invariant series -/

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

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}

variable (h : Read Γ d) (aff : Residual) (k : α → ℕ)
    (leaf : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (j : β → ℕ) (c : ∀ i, GeneratorCoset (s (e i)).G),
        Read Δ (s := fun i => (s (e i)).tail (c i))
          (fun i => ((d (e i)).factor (j i)).after (c i)) →
        Session.Bill Δ (fun i => (s (e i)).tail (c i))
          (fun i => k (e i) * ((d (e i)).factor (j i)).work)
          (fun i => (((d (e i)).factor (j i)).after (c i)).hit))
include h aff leaf

theorem Read.pass (hk : ∀ i, 2 ≤ k i) :
    Session.Bill Γ s (fun i => k i * (d i).work) (fun i => (d i).hit) := by
  refine (Session.Bill.widen (m := fun i => (d i).potential (d i).d.n (k i))
    (A := fun i => ((d i).stage 0).hit) ?_ (fun _ => Nat.sub_le _ _)).change
      (fun i => (d i).end_hit)
  refine h.src.reverse h.left.base.size (fun i j => ((d i).stage j).hit)
    (fun i j => (d i).cost j (k i)) (fun i j => (d i).potential j (k i))
    (fun i => (d i).start_all) (fun i j => (d i).increase j (k i) (hk i)) ?_
  intro β Δ e inc j hj q
  have a := (h.pull inc).component hj
  have b := a.image ((h.pull inc).component (hj.add (Num.const Δ 1)))
  have r := (h.pull inc).above a (fun i => (d (e i)).retained (j i))
  have z := q.change (fun i => ((d (e i)).consecutive (j i)).trans
    (((d (e i)).stage (j i)).high _ ((d (e i)).fixed_face (j i))).symm)
  have w := r.edges b (fun i => (d (e i)).fixed_face (j i))
    (n := fun i => k (e i) * ((d (e i)).factor (j i)).work) z
    (fun {γ Θ f} view c u => leaf (e := e ∘ f)
      ⟨view.port ∘ inc.port,fun l i => (view.value (inc.port l) i).trans (inc.value l (f i))⟩
      (j ∘ f) c u)
  exact (r.finish b (fun i => (d (e i)).fixed_face (j i)) aff w).widen
    (fun i => Nat.add_le_add_right (zero_add _).le _)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
