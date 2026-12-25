module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Loop
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Dispatch
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Job

@[expose] public section

/-!
# Executing the elementary comparison from a singleton program
-/

namespace GI.RAM.QuarticProjection.Inflation.Linear.Job

open Formula
open GI.RAM.Quartic.Aligned.Common

variable {i k : ℕ} {α : Type} (x : α → Job i)

theorem enumerationTransition (s : ∀ a, (x a).M.State)
    (h : ∀ a, (x a).M.Valid (x a).P (s a)) (leaf : EnumerationHasLeaf (k+1) x) :
    Flow k (fun a => (x a).degree) (fun a => (x a).enumerationBudget)
      (fun a => (x a).block (s a)) (fun a => (x a).block ((x a).M.move (x a).L (s a))) := by
  let b := fun a => (x a).flag (s a)
  let tail := fun a => (x a).tail (s a)
  refine (Flow.word (forward x s (First.Restrict.input _))).seq ?_
  refine Flow.branch (x := tail) b ?_ ?_
  · let T := {a // b a = true}
    have sent (a : T) : ∃ j p, (x a.val).M.request (s a.val) = some (j,p) := by
      obtain ⟨⟨j,p⟩,he⟩ := Option.isSome_iff_exists.mp
        (show ((x a.val).M.request (s a.val)).isSome = true from a.property)
      exact ⟨j,p,he⟩
    choose j p hj using sent
    exact enumerationExternal (fun a : T => x a.val) (fun a => s a.val) j p hj
      (fun a => h a.val) (leaf.enumerationPull Subtype.val)
  · let F := {a // b a = false}
    refine (Flow.identity (fun a : F => tail a.val)).congr (fun _ => rfl) ?_
    intro a
    have he : (x a.val).M.request (s a.val) = none :=
      Option.not_isSome_iff_eq_none.mp (Bool.eq_false_iff.mp a.property)
    dsimp only [tail,Job.tail,block]
    rw [Listed.Model.forward,he]
    rfl

theorem enumerationAdvance (leaf : EnumerationHasLeaf (k+2) x) :
    Flow (k+1) (fun z : α × ℕ => (x z.1).degree) (fun z => (x z.1).enumerationBudget)
      (fun z => (x z.1).word z.2) (fun z => (x z.1).word (z.2+1)) := by
  let y := fun z : α × ℕ => x z.1
  have r := enumerationTransition (k := k+1) y (fun z => (y z).state z.2)
    (fun z => (y z).accepts z.2) (leaf.enumerationPull Prod.fst)
  exact r.congr (fun _ => rfl) (fun z => congrArg (y z).block ((y z).next z.2).symm)

theorem enumerationLoop (leaf : EnumerationHasLeaf (k+2) x) :
    Flow k (fun a => (x a).degree) (fun a => (x a).enumerationBudget)
      (fun a => (x a).word 0) (fun a => (x a).word (x a).count) := by
  have h := First.Restrict.input (fun a => (x a).word 0)
  have u := Fields.split (w := fun a => (x a).input)
    (tail := fun a => (x a).M.encode ((x a).state 0)) h
  obtain ⟨W,hW,hv⟩ := width x u.1
  exact Flow.iterate (w := fun a => (x a).word) (steps x (data x u.1))
    hW hv (enumerationAdvance x leaf)

theorem enumerationExecute (leaf : EnumerationHasLeaf (k+2) x) :
    Flow k (fun a => (x a).degree) (fun a => (x a).enumerationBudget)
      (fun a => (x a).input) (fun a => (x a).output) :=
  (Flow.word (start x (First.Restrict.input _))).seq
    ((enumerationLoop x leaf).seq (Flow.word (finish x (First.Restrict.input _))))

end GI.RAM.QuarticProjection.Inflation.Linear.Job
