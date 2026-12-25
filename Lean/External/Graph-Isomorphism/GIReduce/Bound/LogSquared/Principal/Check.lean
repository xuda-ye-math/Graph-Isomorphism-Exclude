module

public import GIReduce.Bound.LogSquared.Principal.Table

@[expose] public section

/-!
# The linear table has short answers even after invalid replies
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Principal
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

variable (ht : F.Exact) (hs : Mixed.Source y.frame F)
open GI.FiniteAlgebra.Transport
variable {N : ℕ} (U : Focused.Early.Space R c w u N e)
    (T : Focused.TablesAt R c w u N work calls)
    (hm : (Matching.packet Available.extent).eval (Scales.mk d).P g.measure ≤ N)
    (I : q.task.LinearTable F)

def table : Dialogue R c w u (Tables.Answer (q.task.top F).range) :=
  letI : Decidable (q.task.Permitted F ht I) := by unfold Task.Permitted; infer_instance
  if h : q.task.Permitted F ht I then
    (matching q main ht hs U T hm I h).body.bind fun a => .done (Linked.Input.clip F.degree a)
  else .done none

variable (f : Inputs R c w u)

theorem short : Tables.Compact F.degree ((table q main ht hs U T hm I).run f) := by
  simp only [table]
  split
  · rw [Query.run_bind,Query.run]
    intro z hz
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [List.length_take]
    exact min_le_left _ _
  exact fun _ hz => nomatch hz

theorem exact_table (h : q.task.Permitted F ht I)
    (hf : Checks f (table q main ht hs U T hm I)) :
    answers ((table q main ht hs U T hm I).run f) = I.solutions := by
  unfold Checks at hf
  simp only [table,dite_eq_left h,Query.requests_bind,Query.requests,List.append_nil] at hf
  have hg := (matching q main ht hs U T hm I h).exact f hf
  simp only [table,dite_eq_left h,Query.run_bind,Query.run,Linked.Input.clip_eq _ hg.2]
  exact hg.1

theorem price_table :
    (table q main ht hs U T hm I).localCost f ≤ work ∧
    ((table q main ht hs U T hm I).requests f).length ≤ calls := by
  simp only [table]
  split
  · rename_i h
    rw [Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests_bind,
      Query.requests,List.append_nil]
    exact (matching q main ht hs U T hm I h).priced f
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩


end GI.LogSquared.Wide.Principal
end
