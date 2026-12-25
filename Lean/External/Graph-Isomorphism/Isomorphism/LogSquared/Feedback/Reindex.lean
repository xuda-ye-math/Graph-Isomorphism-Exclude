module

public import Isomorphism.LogSquared.Feedback.Compose
public import GIReduce.Bound.Pass.Requests

@[expose] public section

/-!
# Changing request labels without changing the sequence of replies
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

universe u v w z u' v'
variable {ι : Type} {Γ : Formula.Context ι}
    {Q : ι → Type u} {R : ι → Type u'}
    {A : ι → Type w} {B : ι → Type z}
    {Reply : ∀ i, Q i → Type v} {Response : ∀ i, R i → Type v'}
    {p : ∀ i, Query (Reply i) (A i)}
    {f : ∀ i, ∀ q, Reply i q} {script : ∀ i, Q i → Script}


theorem events_reindex {X : Type u} {Y : Type u'} {Z : Type w} {ans : Y → Type v}
    (g : X → Y) (p : Query (fun x => ans (g x)) Z)
    (a : ∀ y, ans y) (w : Y → Script) :
    events (p.reindex g) a w = events p (fun x => a (g x)) (fun x => w (g x)) := by
  simp only [events,Query.reindex_requests,List.flatMap_map]

theorem replay_reindex (g : ∀ i, Q i → R i)
    (x : ∀ i, Query (fun y => Response i (g i y)) (A i))
    (a : ∀ i, ∀ q, Response i q) (w : ∀ i, R i → Script) (out : ∀ i, A i → Bits)
    (h : Plays Γ (fun i => events (x i) (fun y => a i (g i y)) (fun y => w i (g i y)))
      (fun i => out i ((x i).run (fun y => a i (g i y))))) :
    Plays Γ (fun i => events ((x i).reindex (g i)) (a i) (w i))
      (fun i => out i (((x i).reindex (g i)).run (a i))) := by
  simp only [events_reindex,Query.reindex_run]
  exact h

end GI.LogSquared.Feedback
end
