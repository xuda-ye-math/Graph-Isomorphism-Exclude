module

public import GIReduce.Bound.Height.Kernel

@[expose] public section

/-!
# The scan has no repeated simple kernel

Distinct retained sections occur at different levels in the normal
series. The upper endpoint of the earlier step lies in the lower
endpoint of the later one. A projection extended from the earlier
step is nontrivial on that endpoint, while the later projection kills it.
-/

namespace GI.Height.Compute

open Service Function Subgroup Vector.Affine.Search

variable {G X : Type} [Group G] {n : ℕ}

theorem Projection.nontrivial {U : Subgroup G} [U.Normal] (z : Projection U n)
    (t : List U) (ht : listGroup t = ⊤) (s : List G) (hs : listGroup s = ⊤)
    {y : Projection G n} (hy : z.extend t ht s hs = some y) : ¬ U ≤ y.p.ker := by
  unfold extend at hy
  split at hy
  · rename_i hw
    cases hy
    intro hl
    obtain ⟨a,ha⟩ := exists_ne (1 : z.T)
    obtain ⟨x,rfl⟩ := z.onto a
    have he := Extension.extend_eq z.p z.onto z.domain t ht
      ((Extension.works_iff z.p z.onto z.domain t ht s hs).mp hw) x
    exact ha (he.symm.trans (MonoidHom.mem_ker.mp (hl x.property)))
  contradiction

variable [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

theorem Scan.pairwise {k : ℕ} (B : Node G (Fintype.card X)) (u : B.Head)
    (r : Scan u.upper k) (hr : r.found.Pairwise fun x y => x.U ≤ y.B) :
    (Scan.advance D s hs B u r).found.Pairwise fun x y => x.U ≤ y.B := by
  apply List.pairwise_append.mpr
  refine ⟨?_,hr,?_⟩
  · cases Candidate.filter D s hs B u <;> simp
  intro x hx y hy
  have he := Candidate.filter_sound D s hs B u (Option.mem_toList.mp hx)
  change x.upper.group ≤ y.B
  rw [he.2]
  exact r.above _ hy

theorem Scan.ordered (k : ℕ) (B : Node G (Fintype.card X))
    (h : Nat.card G ≤ 2 ^ k * Nat.card B.group) :
    (Scan.loop D s hs k B h).found.Pairwise fun x y => x.U ≤ y.B := by
  induction k generalizing B with
  | zero =>
    rw [Scan.loop]
    exact List.Pairwise.nil
  | succ k ih =>
    rw [Scan.loop]
    split
    · exact List.Pairwise.nil
    apply Scan.pairwise
    exact ih _ _

variable (B : Node G (Fintype.card X))

theorem simpleMaps_unique :
    (simpleMaps D s hs B).Pairwise (fun x y => x.p.ker ≠ y.p.ker) := by
  apply List.Pairwise.filterMap _ _ (show (Scan.run D s hs B).found.Pairwise
    (fun x y => x.U ≤ y.B) from Scan.ordered _ _ _ _ _ _)
  intro x y h a ha b hb he
  have hn := Projection.nontrivial (x.sectionMap D) x.gens x.generated s hs ha
  exact hn (h.trans ((y.output_above D s hs b hb).trans he.ge))

theorem simpleMaps_injective :
    Injective fun i => ((simpleMaps D s hs B).get i).p.ker := by
  intro i j he
  have hu := List.pairwise_iff_get.mp (simpleMaps_unique D s hs B)
  exact le_antisymm (le_of_not_gt fun h => hu _ _ h he.symm)
    (le_of_not_gt fun h => hu _ _ h he)

end GI.Height.Compute
