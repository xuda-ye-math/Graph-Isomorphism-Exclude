module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Supply

@[expose] public section

/-!
# S2 projected intersection for all initial tops

Compute the common-top expansion by the adaptive S1 comparison.
Then restore the first side and the second side, retaining the
joint coset at each step. The returned answer is in the actual
source product, ready for the paired quotient intersection.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

variable {r : Tables.Rates} {c : Rules}
    (T : Tables.Reduction r d) (U : Supply a r c j)
    (resolve : ∀ q : s.Ticket w, Query (fun y : F.Request c => y.val.Reply) q.Reply)
    (f : ∀ y : F.Request c, y.val.Reply)

noncomputable abbrev pairs := (s.left w).Pairs (s.right w)

noncomputable def compareRows : Query (fun y : F.Request c => y.val.Reply) (Answer (s.pairs w)) :=
  letI := ((s.left w).pair_injective (s.right w)).decidableEq
  (s.diagonal w).dispatch T (s.options w ord U) ((s.left w).passes (s.right w))
    1 (s.offsetAction w)⁻¹

theorem compareRows_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (s.compareRows w ord T U).requests f, y.val.Good (f y)) :
    values ((s.compareRows w ord T U).run f) =
      (s.left w).agreement (s.right w) (s.offsetAction w) := by
  let := ((s.left w).pair_injective (s.right w)).decidableEq
  exact ((s.diagonal w).dispatch_exact T (s.options w ord U) ((s.left w).passes (s.right w))
    1 (s.offsetAction w)⁻¹ f ht hp hf).trans ((s.left w).equalizer (s.right w) _)

noncomputable def intersect : Query (fun y : F.Request c => y.val.Reply)
    (Answer ((s.source w).D × (s.source w).D)) :=
  let k := fee j a r.operation
  .charge k ((s.compareRows w ord T U).bind fun z =>
    (((s.left w).restore (s.right w) k z).substitute resolve).bind fun out =>
      .charge k (.done ((s.left w).recover (s.right w) out)))

noncomputable def adjust :=
  (s.left w).restore (s.right w) (fee j a r.operation) ((s.compareRows w ord T U).run f)

noncomputable def descendants : List (s.Ticket w) :=
  (s.adjust w ord T U f).requests (fun q => (resolve q).run f)

theorem intersect_run :
    (s.intersect w ord T U resolve).run f =
      (s.left w).recover (s.right w) ((s.adjust w ord T U f).run (fun q => (resolve q).run f)) := by
  simp only [intersect,Query.run,Query.run_bind,Query.run_substitute]
  rfl

theorem intersect_requests :
    (s.intersect w ord T U resolve).requests f = (s.compareRows w ord T U).requests f ++
      (s.descendants w ord T U resolve f).flatMap (fun q => (resolve q).requests f) := by
  simp only [intersect,Query.requests,Query.requests_bind,Query.requests_substitute,List.append_nil]
  rfl

theorem intersect_short :
    Tables.Compact (j.degree+j.degree) ((s.intersect w ord T U resolve).run f) := by
  rw [s.intersect_run]
  exact (s.left w).recover_short (s.right w) _

theorem intersect_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (s.intersect w ord T U resolve).requests f, y.val.Good (f y))
    (hr : ∀ q ∈ s.descendants w ord T U resolve f,
      (∀ y ∈ (resolve q).requests f, y.val.Good (f y)) → q.job.Good ((resolve q).run f)) :
    values ((s.intersect w ord T U resolve).run f) =
      (s.left w).target (s.right w) (s.offsetAction w) := by
  rw [s.intersect_requests] at hf
  have he := s.compareRows_exact w ord T U f ht hp (fun y h => hf y (List.mem_append_left _ h))
  rw [s.intersect_run,adjust]
  apply (s.left w).recover_exact (s.right w) (s.offsetAction w)
  rw [(s.left w).restore_exact (s.right w) _ _ _ (fun q hq => hr q hq (fun y hy =>
    hf y (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,hy⟩)))),he]
  rfl

end GI.Faithful.Ordinary.Frame.Stage
