module

public import GITheory.Bound.Enlarge.Child

@[expose] public section

/-!
# A common minimal-row reduction for restoration children

Choose any minimal original row kernel below the requested one.
All old elements supported at that minimal class vanish in the
requested child. For different classes they fix the requested row.
For the same class they are in the denominator. This gives one
surjection treating both cases.
-/

namespace GI.Faithful.Linked

variable {G Q I J X : Type*} [Group G] [Group Q]

theorem System.minimal_below [Finite I] (S : System G Q I X) (i : I) :
    ∃ j, S.rowKernel j ≤ S.rowKernel i ∧
      ∀ k, S.rowKernel k ≤ S.rowKernel j → S.rowKernel k = S.rowKernel j := by
  let s := {j | S.rowKernel j ≤ S.rowKernel i}
  obtain ⟨j,hj,h⟩ := Set.Finite.exists_minimalFor S.rowKernel s
    (Set.toFinite _) ⟨i,le_refl (S.rowKernel i)⟩
  change S.rowKernel j ≤ S.rowKernel i at hj
  exact ⟨j,hj,fun k hk => le_antisymm hk (h (hk.trans hj) hk)⟩

namespace Projection

variable [DecidableEq J] (P : Projection G Q I X) (A : Grouping P.original J)
    (ha : ∀ i j, P.original.rowKernel i = P.original.rowKernel j → A.label i = A.label j)

abbrev projected (i : I) := (P.coarsen A).child (A.label i)

theorem coarsened_null (i : I) : P.original.null i ≤ (P.projected A i).ker := by
  have h := (P.coarsen A).child_null (A.label i)
  rw [P.coarsen_null] at h
  exact h

include ha in
theorem kill_supported (i j : I) :
    P.original.supports j ≤ (P.projected A i).ker := by
  intro g hg
  by_cases he : P.original.rowKernel j = P.original.rowKernel i
  · unfold projected
    rw [← ha j i he]
    exact (P.coarsen A).child_supported _ g (P.supports_coarsen A ha j g hg)
  exact P.coarsened_null A i ((P.original.supports_iff j g).mp hg i (Ne.symm he))

include ha in
theorem factor_below (i j : I) (hj : P.original.rowKernel j ≤ P.original.rowKernel i) :
    ∃ f : P.original.Factor j →* (P.projected A i).range, Function.Surjective f ∧
      (P.original.supports j).map (P.original.coordinate j) ≤ f.ker := by
  let r := (P.projected A i).rangeRestrict
  have hk : (P.original.coordinate j).ker ≤ r.ker := by
    rw [P.original.coordinate_ker,MonoidHom.ker_rangeRestrict]
    exact ((P.original.null_le j i).mpr hj).trans (P.coarsened_null A i)
  obtain ⟨f,hf⟩ := Simple.descend (P.original.coordinate j) (QuotientGroup.mk'_surjective _) r hk
  refine ⟨f,?_,?_⟩
  · intro y
    obtain ⟨g,rfl⟩ := (P.projected A i).rangeRestrict_surjective y
    exact ⟨_,hf g⟩
  rintro _ ⟨g,hg,rfl⟩
  rw [MonoidHom.mem_ker,hf]
  exact Subtype.ext (P.kill_supported A ha i j hg)

include ha in
theorem minimal_factor [Finite I] (i : I) :
    ∃ j, P.original.rowKernel j ≤ P.original.rowKernel i ∧
      (∀ k, P.original.rowKernel k ≤ P.original.rowKernel j →
        P.original.rowKernel k = P.original.rowKernel j) ∧
      ∃ f : P.original.Factor j →* (P.projected A i).range, Function.Surjective f ∧
        ∀ D : Subgroup (P.original.Factor j), Group.IsPerfect D →
          (∀ N : Subgroup (P.original.Factor j), N.Normal → N ≠ ⊥ → D ≤ N) → D ≤ f.ker := by
  obtain ⟨j,hj,hm⟩ := P.original.minimal_below i
  obtain ⟨f,hf,hk⟩ := P.factor_below A ha i j hj
  exact ⟨j,hj,hm,f,hf,fun D _ h => (P.original.supported_layer j D h hm).trans hk⟩

end Projection
end GI.Faithful.Linked
