module

public import GIReduce.Bound.Quartic.Inflation.Transport.Order

@[expose] public section

/-!
# An exact traversal on the outer positions

The pair of a diagonal element and its source belongs to the graph
subgroup. On this subgroup the marked recursion can use just the
outer action, while singleton tests and compression still use the
supplied faithful domain. Equality includes all generators and visits.
-/

namespace GI.Faithful.Layer.Marked

open GI.Position GI.Position.Equalizer

variable {G H S : Type} [Group G] [Group H] [Group S] {q n : ℕ}
    (p : S →* Wreath G (Fin q)) (f : G →* H)
    (φ : S →* Equiv.Perm (Fin n)) (hi : Function.Injective φ)
    (D : Tables.Subset.Domain f.ker) [DecidableEq f.ker] [DecidableEq S]
    (a : GeneratorCoset (S × S)) (ha : a.solutions ⊆ matched p f)

theorem checked_eq [Fintype f.ker] :
    MarkedGraph.checked a ha (domain p f φ hi D) (Layer.positions f D q)
      (diagonal p f) (marks f q) =
    customCompute (outerAction p f)
      (fun i => single (domain p f φ hi D).action ((domain p f φ hi D).anchor (i,1)))
      (member (domain p f φ hi D)) q Finset.univ
      ((CompareGraph.typed a ha).project (MarkedGraph.graph (diagonal p f))) := by
  rw [MarkedGraph.checked, marks_card]
  refine (restriction p f D).bounded_eq (domain p f φ hi D) _ (member_spec _)
    q Finset.univ (by simp) _ ?_ ?_
  · exact MarkedGraph.prepared a ha (diagonal p f) (marks f q) (preserves p f)
  rw [GeneratorCoset.project_correct]
  rintro _ ⟨z,_,rfl⟩
  exact ⟨z,rfl⟩

theorem run_eq :
    Layer.run p f φ hi D a ha =
      letI := Fintype.ofList D.points D.full
      let R := domain p f φ hi D
      let z := customCompute (outerAction p f)
        (fun i => single R.action (R.anchor (i,1))) (member R) q Finset.univ
        ((CompareGraph.typed a ha).project (MarkedGraph.graph (diagonal p f)))
      ⟨(BudgetTest.shorten (member R) z.answer).map
        (GeneratorCoset.project (MarkedGraph.back (matched p f))), z.visits⟩ := by
  let _ := Fintype.ofList D.points D.full
  rw [Layer.run, MarkedGraph.run, checked_eq]

end GI.Faithful.Layer.Marked
