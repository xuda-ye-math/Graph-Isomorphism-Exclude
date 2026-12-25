module

public import GIReduce.Bound.Height.Joined.Restore

@[expose] public section

/-!
# Returning the full aligned intersection

After both restorations the visible pairs are exactly the image of
the desired set under the two top and point actions. Pullback in the
original product of sides recovers every invisible kernel element.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side) (u : Perm n) (out : Answer (A.Product B))

def projected := out.map (GeneratorCoset.project (A.projectPair B))

theorem projected_eq : values (A.projected B out) = A.projectPair B '' values out := by
  cases out with
  | none => exact (Set.image_empty _).symm
  | some z => exact z.project_correct _

def returnPairs : Answer (G × G) :=
  Tables.shrink (ambient x) ((A.original B).pullAnswer 1 (A.projected B out))

theorem returnPairs_exact (h : values out = A.correlated B u) :
    values (A.returnPairs B out) = A.target B u := by
  have he := (A.projected_eq B out).trans ((congrArg (Set.image (A.projectPair B)) h).trans
    (A.correlated_image B u))
  have hs : values (A.projected B out) ⊆ both x '' RightSet (listGroup (A.source B)) 1 := by
    rw [he]
    exact Set.image_mono (A.target_sub B u)
  apply (Tables.shrink_exact _ _).trans
  apply ((A.original B).pullAnswer_exact _ _ hs).trans
  change RightSet (listGroup (A.source B)) 1 ∩ both x ⁻¹' values (A.projected B out) = _
  rw [he,A.target_full]

theorem returnPairs_short : Tables.Compact (m+m) (A.returnPairs B out) :=
  Tables.shrink_compact _ _

namespace Join

variable [Finite G] {A B} {Φ : ℝ} (J : A.Join B Φ)
    (fee : ℕ) (start : Answer (A.Product B)) (f : J.Answers)

def answer : J.Tree (Answer (G × G)) :=
  (J.restore fee start).bind fun y => .charge fee (.done (A.returnPairs B y))

theorem answer_requests :
    (J.answer fee start).requests f = (J.restore fee start).requests f := by
  rw [answer,Query.requests_bind]
  exact List.append_nil _

theorem answer_run :
    (J.answer fee start).run f = A.returnPairs B ((J.restore fee start).run f) := by
  rw [answer,Query.run_bind]
  rfl

theorem answer_exact (hs : values start = J.expanded u)
    (hf : ∀ t ∈ (J.answer fee start).requests f, t.job.Good (f t)) :
    values ((J.answer fee start).run f) = A.target B u := by
  rw [J.answer_requests] at hf
  rw [J.answer_run]
  exact A.returnPairs_exact B u _ (J.restore_exact fee start f u hs hf)

theorem answer_short : Tables.Compact (m+m) ((J.answer fee start).run f) := by
  rw [J.answer_run]
  exact A.returnPairs_short B _

theorem answer_price :
    (J.answer fee start).localCost f ≤ 3*fee ∧
      ((J.answer fee start).requests f).length ≤ 2 := by
  rw [J.answer_requests,answer,Query.localCost_bind,Query.localCost,Query.localCost]
  obtain ⟨h,c⟩ := J.restore_price fee start f
  exact ⟨by omega,c⟩

end Join

end GI.Faithful.Linked.Presented.Side
