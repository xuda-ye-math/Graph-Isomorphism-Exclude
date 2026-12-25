module

public import GIReduce.Bound.LogSquared.Active.Cells

@[expose] public section

/-!
# From the local matrix to the short input of the preliminary stage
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
variable {v l : ℕ} (B : Cells q z R c w u v l) (f : Inputs R c w u)

def pack (a : Matrix q z) (b : ClippedTop q) : Pair q z :=
  ⟨(raw q z a,b.val),fun i j => (a (i,j)).short,b.property⟩

open GI.FiniteAlgebra.Transport

theorem pack_exact (a : Matrix q z) (b : ClippedTop q)
    (h : (q.task.orbitRows F z).Exact (raw q z a))
    (hb : answers b.val = Matches (q.task.orbitRows F z).action (q.task.orbitRows F z).projected) :
    q.task.OrbitExact F z (pack q z a b).val := ⟨h,hb⟩

def run : Dialogue R c w u (Pair q z) :=
  (batch q z B).bind fun a =>
    (project q main z hn ht hs U T hm (raw q z a)).bind fun b =>
      .done (pack q z a b)

theorem run_correct (hf : Checks f (run q main z hn ht hs U T hm B)) :
    q.task.OrbitExact F z ((run q main z hn ht hs U T hm B).run f).val := by
  unfold Checks at hf
  rw [run,Query.requests_bind,Query.requests_bind,Query.requests,List.append_nil] at hf
  have h := batch_exact q z B f (fun x hx => hf x (List.mem_append_left _ hx))
  rw [run,Query.run_bind,Query.run_bind,Query.run]
  apply pack_exact q z _ _ h
  exact project_exact q main z hn ht hs U T hm _ f h
    (fun x hx => hf x (List.mem_append_right _ hx))

def first : First q z R c w u (area q z * v + work) (area q z * l + calls) where
  body := run q main z hn ht hs U T hm B
  valid := run_correct q main z hn ht hs U T hm B
  prices f := by
    rw [run,Query.localCost_bind,Query.localCost_bind,Query.localCost,Nat.add_zero,
      Query.requests_bind,Query.requests_bind,Query.requests,List.append_nil,List.length_append]
    have h := batch_price q z B f
    have k := project_price q main z hn ht hs U T hm (raw q z ((batch q z B).run f)) f
    exact ⟨Nat.add_le_add h.1 k.1,Nat.add_le_add h.2 k.2⟩


end GI.LogSquared.Wide.Active
end
