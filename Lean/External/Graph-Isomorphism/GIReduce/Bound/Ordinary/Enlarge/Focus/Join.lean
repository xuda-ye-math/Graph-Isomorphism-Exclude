module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Recover

@[expose] public section

/-!
# Joining the possible images of the marked row

The row-entry rectangle law closes the union under the ternary
product. The union therefore has a single coset representation.
All generator lists are shortened after merging.
-/

namespace GI.Faithful.Linked.Input.Mark

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ} {t : Input d m s k n G Q}
    (M : t.Mark l) (i j : Fin k) (R : Fin l → Answer G)

def combine (t : Input d m s k n G Q) (R : Fin l → Answer G) :=
  Tables.shrink t.coverNumbered (GeneratorCoset.merge ((List.finRange l).map R))

theorem combine_short : Tables.Compact m (combine t R) := Tables.shrink_compact _ _

theorem union_eq (h : ∀ q : Fin l,
    values (R q) = M.expanded.cell (M.index i) (finProdFinEquiv (j,q))) :
    (⋃ z ∈ (List.finRange l).map R, (GeneratorCoset.interpret z).solutions) = t.cell i j := by
  ext g
  simp only [Set.mem_iUnion,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨z,⟨q,rfl⟩,hg⟩
    exact ((M.entry i j q g).mp ((h q).le hg)).1
  intro hg
  let q := M.action.act (M.sample i) (t.S.top g)
  exact ⟨R q,⟨q,rfl⟩,(h q).ge ((M.entry i j q g).mpr ⟨hg,rfl⟩)⟩

theorem combine_exact (h : ∀ q : Fin l,
    values (R q) = M.expanded.cell (M.index i) (finProdFinEquiv (j,q))) :
    values (combine t R) = t.cell i j := by
  have he := M.union_eq i j R h
  rw [values,combine,Tables.shrink_exact]
  refine (GeneratorCoset.merge_correct _ ?_).trans he
  rw [he]
  exact fun _ _ _ hg hh hk => t.S.rectangle t.source t.target hg hh hk

private theorem success_length (L : List (GeneratorCoset G)) (hk : L.length ≤ l)
    (hl : ∀ v ∈ L, v.generators.length ≤ m^2) {z : GeneratorCoset G}
    (hz : GeneratorCoset.mergeSuccesses L = some z) : z.generators.length ≤ l*m^2+l := by
  cases L with
  | nil => contradiction
  | cons v L =>
    rw [GeneratorCoset.mergeSuccesses,Option.some.injEq] at hz
    subst z
    simp only [GeneratorCoset.length_mergeList]
    exact Nat.add_le_add ((Query.map_sum_le _ _ _ hl).trans (Nat.mul_le_mul_right _ hk)) hk

theorem merge_length (h : ∀ q, Tables.Compact m (R q)) {z : GeneratorCoset G}
    (hz : GeneratorCoset.merge ((List.finRange l).map R) = some z) :
    z.generators.length ≤ l*m^2+l := by
  refine success_length _ ((List.length_filterMap_le _ _).trans (by simp)) ?_ hz
  intro v hv
  obtain ⟨w,hw,he⟩ := List.mem_filterMap.mp hv
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
  exact h q v he

end GI.Faithful.Linked.Input.Mark
