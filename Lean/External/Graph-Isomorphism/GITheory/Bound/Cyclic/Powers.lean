module

public import GITheory.Bound.Intersection.Short

@[expose] public section

/-!
# Power subgroups of a cyclic normal subgroup

For each positive integer j the subgroup of j-th powers is normal
in the ambient group and has relative index at most j. Its generators
are obtained by powering each of the given generators of the cyclic
subgroup. A generator of the whole cyclic subgroup is not required.
-/

namespace GI.Faithful.Powers

variable {G : Type} [Group G] (A : Subgroup G) [IsCyclic A] (j : ℕ)

theorem commute {x y : G} (hx : x ∈ A) (hy : y ∈ A) : Commute x y :=
  congrArg Subtype.val (isMulCommutative_iff.mp (IsCyclic.isMulCommutative (α := A)) ⟨x,hx⟩ ⟨y,hy⟩)

def group : Subgroup G where
  carrier := {z | ∃ x ∈ A, x^j = z}
  one_mem' := ⟨1,A.one_mem,one_pow _⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,A.mul_mem hx hy,(commute A hx hy).mul_pow j⟩
  inv_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x⁻¹,A.inv_mem hx,inv_pow _ _⟩

theorem le : group A j ≤ A := by
  rintro _ ⟨x,hx,rfl⟩
  exact A.pow_mem hx _

theorem one : group A 1 = A := by
  apply le_antisymm (le A _)
  exact fun x hx => ⟨x,hx,pow_one _⟩

instance normal [A.Normal] : (group A j).Normal where
  conj_mem := by
    rintro _ ⟨x,hx,rfl⟩ g
    exact ⟨_,Subgroup.Normal.conj_mem x hx g,conj_pow⟩

theorem relative [A.Normal] [Finite G] (hj : 0 < j) : (group A j).relIndex A ≤ j := by
  rw [Subgroup.relIndex,Subgroup.index_eq_card]
  let U := (group A j).subgroupOf A
  have : IsCyclic (A ⧸ U) := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective U)
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A ⧸ U)
  rw [← hg]
  apply orderOf_le_of_pow_eq_one hj
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U g
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.mem_subgroupOf.mpr ⟨x.val,x.property,rfl⟩)

theorem index [A.Normal] [Finite G] (hj : 0 < j) : (group A j).index ≤ j * A.index := by
  rw [← Subgroup.relIndex_mul_index (le A j)]
  exact Nat.mul_le_mul_right _ (relative A j hj)

theorem generated (l : List G) (hl : listGroup l = A) :
    listGroup (l.map fun x => x ^ j) = group A j := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    exact ⟨x,hl ▸ Subgroup.subset_closure hx,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [← hl] at hx
  induction hx using Subgroup.closure_induction with
  | mem x h => exact Subgroup.subset_closure (List.mem_map_of_mem h)
  | one => rw [one_pow]; exact Subgroup.one_mem _
  | mul x y hx hy h₁ h₂ =>
    have ha : x ∈ A := hl ▸ hx
    have hb : y ∈ A := hl ▸ hy
    rw [(commute A ha hb).mul_pow]
    exact Subgroup.mul_mem _ h₁ h₂
  | inv x _ h => rw [inv_pow]; exact Subgroup.inv_mem _ h

end GI.Faithful.Powers
