module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Transitions

@[expose] public section

/-!
# Local subgroup restrictions when transitions permute the copies
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule


noncomputable section
namespace TransitionIndex

variable {H X J : Type} [Group H] {k : X → J} {A : J → Type} [∀ j, Group (A j)]
    (D : Transitions H k A) (U : ∀ j, Subgroup (A j))

theorem one (j : J) (x : X) (hx : k x = j) : D.step j 1 x hx = 1 := by
  have h := D.mul j 1 1 x hx
  simp only [one_mul,map_one,Equiv.Perm.one_apply] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

theorem inv (j : J) (g : H) (x : X) (hx : k x = j) :
    D.step j g⁻¹ (D.π g x) ((D.preserves g x).trans hx) = (D.step j g x hx)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← D.mul,inv_mul_cancel,one]

def subgroup : Subgroup H where
  carrier := {g | ∀ j x hx, D.step j g x hx ∈ U j}
  one_mem' j x hx := by rw [one]; exact (U j).one_mem
  mul_mem' {g h} hg hh j x hx := by
    rw [D.mul]
    exact (U j).mul_mem (hg _ _ _) (hh _ _ _)
  inv_mem' {g} hg j x hx := by
    apply (U j).inv_mem_iff.mp
    rw [← inv,inv_inv]
    exact hg _ _ _

def code (g : H) (x : X) : A (k x) ⧸ U (k x) :=
  QuotientGroup.mk (D.step _ g⁻¹ x rfl)⁻¹

theorem code_at (g h : H) (he : code D U g = code D U h) (j : J) (x : X) (hx : k x = j) :
    D.step j g⁻¹ x hx * (D.step j h⁻¹ x hx)⁻¹ ∈ U j := by
  subst j
  have hh := QuotientGroup.eq.mp (congrFun he x)
  rwa [inv_inv] at hh

theorem index_bound [Fintype X] [∀ j, Finite (A j)] :
    (subgroup D U).index ≤ ∏ x, (U (k x)).index := by
  rw [Subgroup.index_eq_card]
  let f (p : H ⧸ subgroup D U) := code D U p.out
  suffices Function.Injective f by
    have h := Nat.card_le_card_of_injective f this
    rw [Nat.card_pi] at h
    exact h
  intro p q he
  refine (Quotient.out_eq p).symm.trans ((QuotientGroup.eq.mpr ?_).trans (Quotient.out_eq q))
  intro j x hx
  have h := code_at D U p.out q.out he j (D.π q.out x) ((D.preserves _ _).trans hx)
  rw [inv,inv_inv] at h
  rw [D.mul]
  exact h

end TransitionIndex
end

end GI.LogSquared.Coordinates

