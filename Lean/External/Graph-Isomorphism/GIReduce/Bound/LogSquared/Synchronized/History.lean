module

public import GIReduce.Bound.LogSquared.Synchronized.Action

@[expose] public section

/-!
# Removing the semantic guard on the actual split trace
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.FullAttachment
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open GI.Abelian.Preliminary Track Focused
variable {d e w u n l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    (a : FullAttachment R e)
open GI.Faithful.Ordinary.Frame.Quartic.Script
variable (price : ℕ) (f : ∀ z, Output a.parent.frame a.labels z)
    (rows : ∀ i j, Sum.inl (i,j) ∈
      (program price a.parent.problem a.system a.base).requests f →
      GI.Faithful.Ordinary.Frame.Quartic.Script.Good a.parent.problem a.system a.parent.pair (.inl (i,j)) (f (.inl (i,j))))
    (seen : Sum.inr a.cells ∈ (program price a.parent.problem a.system a.base).requests f)
    (probe : Relative.Relations.Good a.parent.problem a.system a.base ⟨a.relations,a.short⟩)

include rows seen probe in
theorem reached_gate : a.gate := by
  refine ⟨?_,probe⟩
  intro i j
  rw [trace,List.mem_append,List.mem_singleton] at seen
  have eq := seen.resolve_left (by
    intro h
    obtain ⟨z,_,he⟩ := List.mem_map.mp h
    contradiction)
  have hall := pairs_full a.parent.problem a.system a.base i j
  rw [Sum.inr.inj eq,collect_run f _ _ _ hall]
  exact rows i j (by rw [trace]; exact List.mem_append_left _ (List.mem_map_of_mem hall))


variable (main : GI.CFSG) (hd : 5 ≤ d) (U : Early.Space R c l t n e)
    (T : TablesAt R c l t n work calls) (b fee : ℕ)
    {localWork localCount : ℕ}
    (budget : returnCost j e b + fee + fee ≤ localWork)
    (room : Selected.cost (Early.degree j e) fee work ≤ localWork)
    (one : 1 ≤ localCount)
    (count : Focused.Route.count (Early.degree j e) (Early.degree j e) calls ≤ localCount)
    (go : VectorEntry.At R e hd c l t (.inr a))

include rows seen probe in
theorem replay :
    a.action main hd U T b fee budget room one count go =
      a.ready (a.reached_gate price f rows seen probe) main hd U T b fee budget room one count go :=
  a.action_eq _ main hd U T b fee budget room one count go

end GI.LogSquared.Wide.VectorEntry.FullAttachment
end
