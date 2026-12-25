module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutVolumes

@[expose] public section

/-! # The child archive fits a fixed bound on all descendants -/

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
variable (q : Board) {m : ℕ} {X : Type} (j : Cyclic (ZMod q.p) q.G m X)
    (v : Bases (q.entry j))

abbrev base (q : Board) := baseline q.p q.r q.W

theorem small {N : ℕ} (b : q.base ≤ N) :
    q.W ≤ N ∧ alphabet q.r q.W ≤ N ∧ q.p ≤ N ∧ 2 ≤ N := by
  have w : q.W + alphabet q.r q.W + q.p + 2 ≤ N := (Nat.le_add_left _ _).trans b
  omega

theorem sized {N : ℕ} (b : q.base ≤ N) (h : 0 < m) (a : m ≤ N) (u : v.m ≤ m^2) :
    q.Sized j v N := by
  obtain ⟨ws,_,ps,hN⟩ := q.small b
  exact ⟨h,q.sites.trans ws,hN,q.labels.trans ((Nat.le_add_right _ _).trans b),ps,a,
    u.trans (Nat.pow_le_pow_left a 2)⟩

theorem within {N E : ℕ} (s : q.Sized j v N) (k : ℕ) (hn : N ≤ E) (h : q.base ≤ E)
    (cap : q.u ≤ q.r*q.W) : Archive.Within E (q.pack j v s k) := by
  obtain ⟨hw,ha,_,_⟩ := q.small h
  have kM := q.cutoff cap
  have bb := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_succ_le kM)).trans ha
  have larger {t : Local.Tables} (u : Small (alphabet q.r q.W) t) : Small E t :=
    ⟨u.order.trans ha,u.degree.trans ha,u.forms.trans ha⟩
  refine ⟨hn,(Nat.lt_two_pow_self (n := _)).le.trans bb,bb,
    ⟨q.sites.trans hw,fun j => (q.positions j).trans ha,fun j => (q.names j).1.trans ha,
      fun j => (q.names j).2.trans ha⟩,q.retained.trans hw,
    fun j => (q.old j).order.trans ha,fun i => larger (q.paired _),?_,?_⟩
  · exact (List.length_map _).le.trans (q.retained.trans hw)
  intro j₀
  change Small E (q.s.pool.get j₀)
  have u : ∀ x ∈ q.s.pool, Small E x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact larger (q.old i)
  exact u _ (List.get_mem _ _)

end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
