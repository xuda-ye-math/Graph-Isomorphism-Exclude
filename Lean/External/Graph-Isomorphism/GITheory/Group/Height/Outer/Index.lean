module

public import GITheory.Group.Height.Outer.Section
public import GITheory.Group.Simple.Conjugation

@[expose] public section

/-!
# A single outer coordinate or the position action

The proof uses simplicity of the target twice. The kernel of the
position action either dies or still maps onto the target. In the
second case the quotient descends through a single outer coordinate.
-/

namespace GI.Height.OuterBudget

open GI.Simple

variable {G T S I : Type} [Group G] [Group T] [Group S] [Finite I]
    [IsSimpleGroup S] [Group.IsPerfect S] [IsSimpleGroup T] [Group.IsPerfect T]
    {M : Subgroup G} [M.Normal]

theorem index_or_coordinate (e : M ≃* (I → T)) (p : G →* S)
    (hp : Function.Surjective p) (hm : M ≤ p.ker)
    (hc : Subgroup.centralizer (M : Set G) ≤ p.ker) :
    (indexPerm e).ker ≤ p.ker ∨
      ∃ i : I, ∃ q : ((outerCoordinate i).comp (fixedMap e)).range →* S,
        Function.Surjective q ∧
          ∀ x, q (((outerCoordinate i).comp (fixedMap e)).rangeRestrict x) = p x.val := by
  let K := (indexPerm e).ker
  by_cases h : K ≤ p.ker
  · exact Or.inl h
  right
  have ht := map_ker_eq_top p hp (indexPerm e) h
  let q := p.comp K.subtype
  have hq : Function.Surjective q := by
    intro s
    obtain ⟨g,hg,rfl⟩ := Subgroup.mem_map.mp (show s ∈ K.map p from ht.symm ▸ Subgroup.mem_top _)
    exact ⟨⟨g,hg⟩,rfl⟩
  let f := fun i => (outerCoordinate i).comp (fixedMap e)
  have hk : (⨅ i ∈ (Set.univ : Set I), (f i).ker) ≤ q.ker := by
    intro x hx
    apply kill_inner e p hm hc x.val
    apply inner_of_coordinates (fixedMap e x)
    intro i
    exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx i) (Set.mem_univ _)
  obtain ⟨i,_,hi⟩ := factors_kernel q hq f Set.univ Set.finite_univ hk
  exact ⟨i,descend_range (f i) q hq hi⟩

theorem index_kernel_of_no_section (e : M ≃* (I → T)) (p : G →* S)
    (hp : Function.Surjective p) (hm : M ≤ p.ker)
    (hc : Subgroup.centralizer (M : Set G) ≤ p.ker) (hs : ¬ IsSection (Outer T) S) :
    (indexPerm e).ker ≤ p.ker := by
  rcases index_or_coordinate e p hp hm hc with hk|⟨i,q,hq,_⟩
  · exact hk
  exact (hs ⟨_,q,hq⟩).elim

theorem Low.index_kernel [Finite T] [Finite S] (h : Low T)
    (e : M ≃* (I → T)) (p : G →* S)
    (hp : Function.Surjective p) (hm : M ≤ p.ker)
    (hc : Subgroup.centralizer (M : Set G) ≤ p.ker)
    (hs : 256 * max (2^64) (volume T) < (price S)^2) :
    (indexPerm e).ker ≤ p.ker :=
  index_kernel_of_no_section e p hp hm hc (h.no_section hs)

end GI.Height.OuterBudget
