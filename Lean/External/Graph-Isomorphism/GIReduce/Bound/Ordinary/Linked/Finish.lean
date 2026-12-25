module

public import GIReduce.Bound.Ordinary.Linked.JoinSize

@[expose] public section

/-!
# Solving a linked problem by rooted rows

Compute one matrix of all prescribed root images. Merge the
solutions inside each target component before projecting them on
the common top. The final table recovers all independent components
at once. No enumeration of a tuple of component images is needed.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [DecidableEq G]
    {d m s k n l a : ℕ} (t : Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l)) {j : Internal d} {F : Frame j}
    {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (R : t.Routed A F c r p a)
    (f : ∀ y : F.Request c, y.val.Reply)

include R in
omit [DecidableEq G] in
theorem bundled : (t.bundle A).Limits F c r p :=
  ⟨R.support,R.width,R.top,R.index⟩

abbrev matrixQuery := gather (t.callBranch A T R)

def linked : Query (fun y : F.Request c => y.val.Reply) (Answer G) :=
  (t.matrixQuery A T R).bind fun M =>
    .charge (t.width^(16+r.operation))
      ((t.bundle A).recover T (t.bundled A R) (t.assembled A M))

theorem matrix_short : ShortRows ((t.matrixQuery A T R).run f) m := by
  intro i v
  rw [matrixQuery,gather_at]
  exact t.branch_short A T R i v f

theorem matrix_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (t.matrixQuery A T R).requests f, y.val.Good (f y)) :
    t.ExactBranches A ((t.matrixQuery A T R).run f) := by
  intro i v
  rw [matrixQuery,gather_at]
  exact t.branch_exact A T R i v f ht hp fun _ h =>
    hf _ (entry_requests _ f i v h)

theorem linked_short : Tables.Compact m ((t.linked A T R).run f) := by
  rw [linked,Query.run_bind,Query.run]
  exact recover_short _ _ _ _ _

theorem linked_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (t.linked A T R).requests f, y.val.Good (f y)) :
    values ((t.linked A T R).run f) = t.solutions := by
  obtain ⟨L⟩ := R.linked
  rw [linked,Query.requests_bind,Query.requests] at hf
  rw [linked,Query.run_bind,Query.run,← t.bundle_exact A]
  have he := t.matrix_exact A T R f ht hp (fun _ h => hf _ (List.mem_append_left _ h))
  exact recover_exact _ T (t.bundled A R) _ f ht hp L.grouped_independent
    (t.assembled_exact _ _ he) (t.assembled_short A _) (fun _ h => hf _ (List.mem_append_right _ h))

end GI.Faithful.Linked.Input
