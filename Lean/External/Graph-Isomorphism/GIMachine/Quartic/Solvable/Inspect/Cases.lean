module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame

@[expose] public section

/-!
# The two exits of a normal commuting algebra inspection

The optional decision is independent of the type of the continuation.
An absent decision certifies that the tested algebra is a domain, so
the caller can continue with any proof-dependent field computation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Frame

open GI.FiniteAlgebra

variable (F : Frame) (hn : 0 < F.N.dimension) (s : List F.N.G)
    [(listGroup s).Normal] (ha : F.N.action.Commuting (listGroup s))

def inspect := F.N.inspectWith hn s ha some (fun _ => none)

variable {α : Type*} (stop : F.N.Decision → α)
    (next : IsDomain (F.N.algebra (listGroup s)) → α)

private theorem reached {β : Sort*} (f : β → α) (x : β) : ∃ y, f x = f y := ⟨x,rfl⟩

theorem inspect_cases :
    match F.inspect hn s ha with
    | some d => F.N.inspectWith hn s ha stop next = stop d
    | none => ∃ hd, F.N.inspectWith hn s ha stop next = next hd := by
  unfold inspect Dispatch.Frame.inspectWith
  dsimp only
  split_ifs <;> first | rfl | exact reached next _

theorem inspect_stop {d} (he : F.inspect hn s ha = some d) :
    F.N.inspectWith hn s ha stop next = stop d := by
  have h := F.inspect_cases hn s ha stop next
  rwa [he] at h

theorem inspect_next (he : F.inspect hn s ha = none) :
    ∃ hd, F.N.inspectWith hn s ha stop next = next hd := by
  have h := F.inspect_cases hn s ha stop next
  rwa [he] at h

end GI.RAM.First.Quartic.Inflation.Solvable.Frame
