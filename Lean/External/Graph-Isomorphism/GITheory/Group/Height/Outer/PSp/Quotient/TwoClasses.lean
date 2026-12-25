module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Index

@[expose] public section

/-!
# The stabilizer of one of two conjugacy classes

If all automorphic images outside the initial conjugacy class are
conjugate to one another, two coset representatives suffice. The proof
does not require a choice of an automorphism exchanging the classes
when every automorphism fixes the initial class.
-/

namespace GI.Height.OuterBudget.Symp

variable {T : Type*} [Group T]

def classStabilizer (x : T) : Subgroup (MulAut T) where
  carrier := {a | IsConj x (a x)}
  one_mem' := IsConj.refl x
  mul_mem' := by
    intro a b ha hb
    exact IsConj.trans ha (a.toMonoidHom.map_isConj hb)
  inv_mem' := by
    intro a ha
    have h := a.symm.toMonoidHom.map_isConj (IsConj.symm ha)
    change IsConj (a.symm (a x)) (a.symm x) at h
    rw [a.symm_apply_apply] at h
    exact h

theorem class_coset (x : T) {a b : MulAut T} (h : IsConj (a x) (b x)) :
    (QuotientGroup.mk a : MulAut T ⧸ classStabilizer x) = QuotientGroup.mk b := by
  apply QuotientGroup.eq.mpr
  have he := a.symm.toMonoidHom.map_isConj h
  change IsConj (a.symm (a x)) (a.symm (b x)) at he
  rw [a.symm_apply_apply] at he
  exact he

theorem two_classes (x : T)
    (h : ∀ a b : MulAut T, ¬ IsConj x (a x) → ¬ IsConj x (b x) → IsConj (a x) (b x)) :
    ∃ U : Subgroup (MulAut T), U.index ≤ 2 ∧ ∀ a ∈ U, IsConj x (a x) := by
  by_cases hs : ∀ a : MulAut T, IsConj x (a x)
  · exact ⟨⊤,by simp,fun a _ => hs a⟩
  obtain ⟨a,ha⟩ := not_forall.mp hs
  refine ⟨classStabilizer x,?_,fun _ ha => ha⟩
  let f : Bool → MulAut T ⧸ classStabilizer x :=
    fun i => QuotientGroup.mk (if i then a else 1)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    by_cases hb : IsConj x (b x)
    · exact ⟨false,class_coset x (a := 1) hb⟩
    exact ⟨true,class_coset x (h a b ha hb)⟩
  rw [Subgroup.index_eq_card]
  exact (Nat.card_le_card_of_surjective f hf).trans (by simp [Nat.card_eq_fintype_card])

end GI.Height.OuterBudget.Symp
