module

public import GIReduce.Bound.LogSquared.Central.Price

@[expose] public section

/-!
# Solving the base intersection modulo the cyclic subgroup

Use the short action on every coordinate together with the permutation
of the coordinates themselves. The full preimage condition is needed
on the right side only, since the lift stays in the left coset.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ScalarTable
open GI.Faithful GI.FiniteAlgebra.Transport GI.Vector.Affine
variable {d n : ℕ} (t : TopQuestion d) (π : t.J.cover.group →* Perm n)

def small : t.Source →* Perm (t.q+t.q*n) :=
  (Wreath.numbered t.q (MonoidHom.id (Perm n))).comp (Wreath.map (Fin t.q) π)

def lift : Lifts (small t π) (listGroup t.plain.left.generators) :=
  Lifts.compute t.faithful (MonoidHom.id _) t.faithful_injective Function.injective_id
    (small t π) t.plain.left.generators

variable (E : Short.Engine)

def meet := Short.run (t.plain.left.project (small t π)) (t.plain.right.project (small t π)) E

def plain : t.plain.Reply :=
  (lift t π).pullAnswer t.plain.left.rep (meet t π E).1

variable (hp : π.ker = (t.J.powerCover 1).denominator)

include hp in
theorem small_kernel : (small t π).ker = (t.powerTarget 1).ker := by
  rw [small,MonoidHom.ker_comp_of_injective _ _
    (Wreath.numbered_injective _ _ Function.injective_id)]
  ext x
  change x ∈ (Wreath.map (Fin t.q) π).ker ↔
    x ∈ (Wreath.map (Fin t.q) (t.J.powerCover 1).project).ker
  exact (Wreath.map_kernel π x).trans ((by rw [hp.trans (t.J.powerCover 1).ker_project.symm]; rfl :
    ((∀ i, x.base i ∈ π.ker) ∧ x.outer = 1) ↔
    ((∀ i, x.base i ∈ (t.J.powerCover 1).project.ker) ∧ x.outer = 1)).trans
    (Wreath.map_kernel _ x).symm)

theorem pull_exact {G : Type} [Group G] {m : ℕ}
    (f : G →* Perm m) (a b : GeneratorCoset G) (L : Lifts f (listGroup a.generators))
    (hr : f.ker ≤ listGroup b.generators) :
    (GeneratorCoset.interpret (L.pullAnswer a.rep
      (Short.run (a.project f) (b.project f) E).1)).solutions = a.solutions ∩ b.solutions := by
  have hs : f ⁻¹' (b.project f).solutions = b.solutions := by
    rw [GeneratorCoset.solutions,GeneratorCoset.project,listGroup_map,lift_coset,
      Subgroup.comap_map_eq,sup_eq_left.mpr hr]
    rfl
  have he : (GeneratorCoset.interpret (Short.run (a.project f) (b.project f) E).1).solutions =
      (a.project f).solutions ∩ (b.project f).solutions := Short.exact _ _ E
  rw [GeneratorCoset.project_correct] at he
  refine (L.pullAnswer_exact a.rep _ (he.le.trans Set.inter_subset_left)).trans ?_
  change a.solutions ∩ f ⁻¹' _ = _
  rw [he,Set.preimage_inter,hs,← Set.inter_assoc,Set.inter_eq_self_of_subset_left
    (Set.subset_preimage_image f a.solutions)]

include hp in
theorem plain_exact : t.plain.Exact (plain t π E) := by
  let f := small t π
  have hr : f.ker ≤ listGroup t.plain.right.generators := by
    rw [show f.ker = _ from small_kernel t π hp]
    exact t.plain.right_full
  exact pull_exact E f t.plain.left t.plain.right (lift t π) hr

end GI.LogSquared.ScalarTable
