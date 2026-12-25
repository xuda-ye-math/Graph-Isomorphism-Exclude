module

public import GITheory.Auxiliary.Common.Equation

@[expose] public section

/-!
# The group of permutation labels and their images

There is no choice of a homomorphic lift. A pair of a permutation
label and a common unit is retained whenever some physical correction
realizes it.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)

theorem rel_one : R.Rel A 1 1 := by
  rw [Rel,map_one,push_one,Units.val_one]
  rfl

theorem one_label : R.Label A 1 1 := ⟨1,R.rel_one A⟩

namespace Supports

variable {R A} (s : R.Supports A)
    {p q : Mˣ} {g h : G} {t w : A.Pair}

include s in
theorem prod (hp : R.Rel A t p) (hq : R.Rel A w q) : R.Rel A (t*w) (p*q) := by
  rw [Rel,map_mul,push_mul,show push R.x (A.matrix t) = _ from hp]
  exact s.multiply hq _

include s in
theorem inverse (hp : R.Rel A t p) : R.Rel A t⁻¹ p⁻¹ := by
  apply push_injective (A.matrix t)
  change push (push R.x (A.matrix t⁻¹)) (A.matrix t) =
    push (R.read (p⁻¹).val) (A.matrix t)
  rw [map_inv,inv_push,s.multiply hp,Units.inv_mul]
  rfl

include s in
theorem mul (hp : R.Label A g p) (hq : R.Label A h q) : R.Label A (g*h) (p*q) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  refine ⟨u*v,?_⟩
  have he := s.prod hu hv
  rw [Prod.mk_mul_mk] at he
  exact he

include s in
theorem inv (hp : R.Label A g p) : R.Label A g⁻¹ p⁻¹ := by
  obtain ⟨u,hu⟩ := hp
  exact ⟨u⁻¹,s.inverse hu⟩

variable (C : Subalgebra F M) [Finite M]

def labels : Subgroup (G × Mˣ) where
  carrier := {t | R.Label A t.1 t.2 ∧ t.2.val ∈ C}
  one_mem' := ⟨R.one_label A,C.one_mem⟩
  mul_mem' := fun ha hb => ⟨s.mul ha.1 hb.1,C.mul_mem ha.2 hb.2⟩
  inv_mem' := fun ha => ⟨s.inv ha.1,inverse_mem C ha.2⟩

theorem labels_iff (z : G × Mˣ) :
    z ∈ s.labels C ↔ R.Label A z.1 z.2 ∧ z.2.val ∈ C := Iff.rfl

end Supports

end Regular

end GI.Auxiliary.Common
