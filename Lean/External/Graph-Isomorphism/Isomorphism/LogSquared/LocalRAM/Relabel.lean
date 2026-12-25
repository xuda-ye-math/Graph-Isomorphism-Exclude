module

public import GIReduce.Bound.Pass.Requests

@[expose] public section

/-!
# Transporting reached requests and their complete scripts
-/

set_option autoImplicit false
namespace GI.LogSquared.Feedback.Pass

variable {Q : Type*} {R : Type*} {A : Type*} {E : Type*} {Reply : R → Type*}
    (tag : Q → R) (f : ∀ r, Reply r)
    (t : Query (fun q => Reply (tag q)) A) (s : R → List E)

theorem pullLog :
    ((t.reindex tag).requests f).flatMap s =
      (t.requests (fun q => f (tag q))).flatMap (fun q => s (tag q)) := by
  rw [Query.reindex_requests, List.flatMap_map]

theorem pullReached (q : Q) (h : q ∈ t.requests (fun x => f (tag x))) :
    tag q ∈ (t.reindex tag).requests f := by
  rw [Query.reindex_requests]
  exact List.mem_map.mpr ⟨q, h, rfl⟩

end GI.LogSquared.Feedback.Pass
