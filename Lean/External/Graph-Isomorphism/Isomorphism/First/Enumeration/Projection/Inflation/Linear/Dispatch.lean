module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Dispatch
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Job

@[expose] public section

/-!
# External comparison and return
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Linear

open Formula First.Restrict
open GI.RAM.Quartic.Aligned.Common

variable {i k : ℕ} {α β : Type} {Γ : Context α}

def EnumerationHasLeaf (k : ℕ) (x : α → Job i) : Prop :=
  ∀ {β : Type} (e : β → α) (j : ∀ b, Fin (x (e b)).M.q) (p : ∀ b, (x (e b)).M.Pair),
    (∀ b, (x (e b)).P (j b) (p b)) →
    Flow k (fun b => (x (e b)).degree) (fun b => (x (e b)).enumerationBudget)
      (fun b => request (x (e b)).N (x (e b)).t (x (e b)).B (x (e b)).U (j b) (p b))
      (fun b => (x (e b)).M.answer ((x (e b)).L (j b) (p b)))

theorem EnumerationHasLeaf.enumerationPull {x : α → Job i} (leaf : EnumerationHasLeaf k x) (e : β → α) : EnumerationHasLeaf k (x ∘ e) :=
  fun {_} f => leaf (e ∘ f)

namespace Job

variable (x : α → Job i) (s : ∀ a, (x a).M.State)

variable (j : ∀ a, Fin (x a).M.q) (p : ∀ a, (x a).M.Pair)
    (sent : ∀ a, (x a).M.request (s a) = some (j a,p a))

include sent

theorem enumerationExternal (h : ∀ a, (x a).M.Valid (x a).P (s a)) (leaf : EnumerationHasLeaf (k+1) x) :
    Flow k (fun a => (x a).degree) (fun a => (x a).enumerationBudget)
      (fun a => (x a).tail (s a)) (fun a => (x a).block ((x a).M.move (x a).L (s a))) := by
  have call := leaf id j p (fun a => h a _ _ (sent a))
  exact (Flow.word (begin_call x s j p sent (First.Restrict.input _))).seq
    ((call.framed (fun a => (x a).save (s a))).seq
      (Flow.word (end_call x s j p sent (First.Restrict.input _))))

end Job
end GI.RAM.QuarticProjection.Inflation.Linear
