module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutTransport
public import Isomorphism.LogSquared.FrameRAM.LocalLog
public import Isomorphism.LogSquared.FrameRAM.Amount

@[expose] public section

/-! # Reading both product lists and their exact logarithmic weights -/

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
namespace Board
namespace Read
variable {α : Type} {Γ : Formula.Context α} {q : α → Board}
variable (h : Read Γ q)
include h

theorem directory : Directory Γ (fun i => (q i).s.order) := by
  refine ⟨⟨h.back.count,Num.const _ 1,?_⟩,?_⟩
  · intro β Δ e k j hj
    exact (h.back.access k (fun i => (q (e i)).s.sites.rows.get (j i))
      (hj.congr fun i => (Roster.rank_at _ (j i)).symm)).order
  intro β Δ e k j hj
  exact (h.back.access k (fun i => (q (e i)).s.sites.rows.get (j i))
    (hj.congr fun i => (Roster.rank_at _ (j i)).symm)).toRead.one

theorem order : RegularOrder.Read Γ (fun i => (q i).target) := by
  refine ⟨h.front.count,h.directory.read.degree.congr
    (fun i => (List.length_finRange (n := (q i).s.order.degree)).symm),?_⟩
  intro β Δ e inc j hj
  exact (h.front.access inc (fun i => (q (e i)).d.sites.rows.get (j i))
    (hj.congr fun i => (Roster.rank_at _ (j i)).symm)).order

theorem amount : Num Γ (fun i => fullAmount (q i).d.b) := by
  let n := fun i => (q i).d.sites.rows.length
  have w := Cap.log_num h.order.widths
  apply (h.front.count.sumFin (f := fun i j =>
    Nat.clog 2 (((q i).d.labels ((q i).d.sites.rows.get j)).rows.length)) w).congr
  intro i
  let f := fun j => Nat.clog 2 (((q i).d.labels j).rows.length)
  have all : (q i).d.sites.rows.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun j => List.mem_toFinset.mpr ((q i).d.sites.all j)
  rw [← Fin.sum_ofFn]
  simp only [List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map (q i).d.sites.rows f,
    ← List.sum_toFinset _ (q i).d.sites.unique,all]
  exact Finset.sum_congr rfl fun j _ => congrArg (Nat.clog 2) (length_card ((q i).d.labels j))

theorem cutoff : Num Γ (fun i => (activeLimits (q i).d.b threshold).M) :=
  let a := (Num.const Γ 32).mul h.fund.radius
  Meter.threshold h.amount (a.mul (Num.const Γ (threshold+1)))
    ((Num.const Γ 65).mul (Cap.fixed_power a 2))

theorem capNum : Num Γ (fun i => 2^(activeLimits (q i).d.b threshold).M) := by
  obtain ⟨n,z,w⟩ := grant h.prime h.fund
  apply (clipped z (Num.const Γ 2) h.cutoff (fun _ => by decide)).congr
  intro i
  exact min_eq_right ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_of_succ_le ((q i).cutoff (h.cap i)))).trans ((q i).small (w i)).2.1)

end Read
end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
