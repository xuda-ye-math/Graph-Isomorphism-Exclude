module

public import GITheory.Bound.Linked.Support

@[expose] public section

/-!
# Independence can be tested on kernel generators

An element is admissible at a given row if its action on the row
can be realized by an element fixing the other active rows. Within
the top kernel this property is closed under multiplication and
inverse, including when the point action is nonfaithful.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X : Type*} [Group G] [Group Q] (S : System G Q I X)

def realizable (i : I) : Subgroup G where
  carrier := {g | S.top g = 1 ∧ ∃ h ∈ S.supported i,
    ∀ x ∈ S.fiber i, S.points.act x g = S.points.act x h}
  one_mem' := ⟨map_one _,1,(S.supported i).one_mem,fun _ _ => rfl⟩
  mul_mem' := by
    rintro g k ⟨hg,u,hu,he⟩ ⟨hk,v,hv,hf⟩
    refine ⟨by rw [map_mul,hg,hk,one_mul],u*v,(S.supported i).mul_mem hu hv,?_⟩
    intro x hx
    rw [S.points.act_mul,S.points.act_mul,hf _ (S.preserve hg hx),he _ hx]
  inv_mem' := by
    rintro g ⟨hg,u,hu,he⟩
    have hk : S.top g⁻¹ = 1 := by rw [map_inv,hg,inv_one]
    refine ⟨hk,u⁻¹,(S.supported i).inv_mem hu,?_⟩
    intro x hx
    have hh := he _ (S.preserve hk hx)
    rw [S.points.inv_act] at hh
    exact ((S.points.act_eq_iff _ _ _).mp hh.symm).symm

theorem independent_on (l : List G) (hl : listGroup l = S.top.ker) :
    S.Independent ↔ ∀ i g, g ∈ l → ∃ h ∈ S.supported i,
      ∀ x ∈ S.fiber i, S.points.act x g = S.points.act x h := by
  constructor
  · exact fun h i g hg => h i g (hl.le (Subgroup.subset_closure hg))
  intro h i g hg
  have he : listGroup l ≤ S.realizable i :=
    (Subgroup.closure_le _).mpr (fun x hx =>
      ⟨hl.le (Subgroup.subset_closure hx),h i x hx⟩)
  rw [hl] at he
  exact (he hg).2

end GI.Faithful.Linked.System
