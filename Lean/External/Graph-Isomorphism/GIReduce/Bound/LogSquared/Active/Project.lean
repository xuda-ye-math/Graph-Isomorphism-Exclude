module

public import GIReduce.Bound.LogSquared.Active.Branches

@[expose] public section

/-!
# A table on the actual top image of the orbit sums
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


def matchGrid (ok : q.task.orbitValid F z ht grid = true) :
    Focused.Match R c w u work calls F.degree (q.task.orbitChecked F z ht grid ok) :=
  Equations.headMatch main y U (q.task.orbitNumbered F ht)
    ((q.task.top_size F ht).trans hs.top) T _ ((q.task.orbit_packet F z hn ht grid ok).trans hm)

abbrev ClippedTop := {a : Tables.Answer (q.task.top F).range // Tables.Compact F.degree a}

def clip (a : Tables.Answer (q.task.top F).range) : ClippedTop q := by
  refine ⟨Linked.Input.clip F.degree a,?_⟩
  intro b hb
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [List.length_take]
  exact min_le_left _ _

def project : Dialogue R c w u (ClippedTop q) :=
  if ok : q.task.orbitValid F z ht grid = true then
    (matchGrid q main z hn ht hs U T hm grid ok).body.bind fun a => .done (clip q a)
  else .done (clip q none)

variable (f : Inputs R c w u)

theorem project_price :
    (project q main z hn ht hs U T hm grid).localCost f ≤ work ∧
    ((project q main z hn ht hs U T hm grid).requests f).length ≤ calls := by
  unfold project
  split
  · rename_i h
    rw [Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests_bind,
      Query.requests,List.append_nil]
    exact (matchGrid q main z hn ht hs U T hm grid h).priced f
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩


end GI.LogSquared.Wide.Active
end
