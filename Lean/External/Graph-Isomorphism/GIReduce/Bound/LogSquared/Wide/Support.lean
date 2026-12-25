module

public import GIReduce.LogSquared.Tables.Packet
public import GIReduce.Bound.Ordinary.Scope
public import GIReduce.Bound.Intersection.Bridge

@[expose] public section

/-!
# Restricting a coset to the subgroup which contains it

The representative has to be retained even if the generator list
is empty. No enumeration of the containing subgroup is required.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}

def letters (a : GeneratorCoset G) := a.rep :: a.generators

theorem supports (a : GeneratorCoset G) (S : Subgroup G) :
    listGroup (letters a) ≤ S ↔ a.solutions ⊆ (S : Set G) := by
  rw [letters,listGroup_cons_le]
  constructor
  · rintro ⟨hr,hg⟩ x hx
    have hh := S.mul_mem (hg (mem_rightSet.mp hx)) hr
    rwa [inv_mul_cancel_right] at hh
  intro h
  have hr : a.rep ∈ S := h (mem_rightSet_self _ _)
  refine ⟨hr,fun x hx => ?_⟩
  have hh := S.mul_mem (h ((mul_mem_rightSet _ _ _).mpr hx)) (S.inv_mem hr)
  rwa [mul_inv_cancel_right] at hh

variable (S : Subgroup G) (a : GeneratorCoset G) (ha : a.solutions ⊆ (S : Set G))

def restrict : GeneratorCoset S :=
  let h := (listGroup_cons_le _ _ _).mp ((supports a S).mpr ha)
  ⟨Service.liftList S a.generators h.2,⟨a.rep,h.1⟩⟩

theorem forget : (restrict S a ha).project S.subtype = a := by
  simp only [restrict,GeneratorCoset.project,Service.liftList_map]
  rfl

theorem forget_set : S.subtype '' (restrict S a ha).solutions = a.solutions := by
  rw [← GeneratorCoset.project_correct,forget]

theorem full {f : S →* H} {μ : G →* H}
    (he : ∀ x, f x = μ x.val) (hk : μ.ker ≤ listGroup a.generators) :
    f.ker ≤ listGroup (restrict S a ha).generators := by
  rw [restrict,Service.liftList_eq]
  intro x hx
  exact hk (MonoidHom.mem_ker.mpr ((he x).symm.trans (MonoidHom.mem_ker.mp hx)))

def extend (z : Option (GeneratorCoset S)) := z.map (GeneratorCoset.project S.subtype)

theorem extend_exact (b : GeneratorCoset G) (hb : b.solutions ⊆ (S : Set G))
    (z : Option (GeneratorCoset S)) (hz : (GeneratorCoset.interpret z).solutions =
      (restrict S a ha).solutions ∩ (restrict S b hb).solutions) :
    (GeneratorCoset.interpret (extend S z)).solutions = a.solutions ∩ b.solutions := by
  rw [extend,projected_solutions,hz,Set.image_inter S.subtype_injective,forget_set,forget_set]

end GI.LogSquared.Wide
