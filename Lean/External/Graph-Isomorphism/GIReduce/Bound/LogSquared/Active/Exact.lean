module

public import GIReduce.Bound.LogSquared.Active.Project

@[expose] public section

/-!
# Exactness and packet room at the original top
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

open GI.Abelian.Preliminary GI.Vector.Affine
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
variable (ht : F.Exact) (hs : Mixed.Source y.frame F) {N : ℕ}
    (U : Focused.Early.Space R c w u N e)
    (T : Focused.TablesAt R c w u N work calls)
    (hm : ((g.single hd).measure^12)^14 ≤ N)
    (grid : q.task.OrbitGrid F z)

open GI.FiniteAlgebra.Transport

theorem project_exact (f : Inputs R c w u) (h : (q.task.orbitRows F z).Exact grid)
    (hf : Checks f (project q main z hn ht hs U T hm grid)) :
    answers ((project q main z hn ht hs U T hm grid).run f).val =
      Matches (q.task.orbitRows F z).action (q.task.orbitRows F z).projected := by
  have hv := q.task.orbitValid_of_exact F z ht grid h
  unfold Checks at hf
  rw [project,dite_eq_left hv,Query.requests_bind,Query.requests,List.append_nil] at hf
  have hg := (matchGrid q main z hn ht hs U T hm grid hv).exact f hf
  rw [project,dite_eq_left hv,Query.run_bind,Query.run]
  dsimp only [clip]
  rw [Linked.Input.clip_eq _ hg.2]
  exact hg.1.trans (q.task.orbitChecked_exact F z ht grid hv h)

set_option exponentiation.threshold 2048 in
theorem gridRoom (hg : g.measure ≤ Cost.extent j e ^ 10) (hd : 5 ≤ d)
    (hr : Equations.tablePower e ≤ w) :
    ((g.single hd).measure^12)^14 ≤ Origin.size j w w := by
  apply le_trans _ (Equations.rows_fit j hr)
  apply Nat.pow_le_pow_left
  apply (Nat.pow_le_pow_left ((g.single_size hd).trans (Nat.pow_le_pow_left hg 13)) 12).trans
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le (j.min_measure.trans
    (Cost.room j e))) (by unfold Equations.rowPower; omega)


end GI.LogSquared.Wide.Active
end
