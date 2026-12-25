module

public import GITheory.Algebra.Finite.Solvable.Conjugation

@[expose] public section

/-!
# Direct sums of the label ranges

The primitive central idempotents span the identity and annihilate one
another. A missing label therefore witnesses properness of any partial
sum, and all the ranges together have total dimension at most the ambient
dimension.
-/

namespace GI.FiniteAlgebra.Solvable

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : Subalgebra F (End F V)}

abbrev part (b : Label B) := b.val.val.range

theorem part_nonzero (b : Label B) : part b ≠ ⊥ :=
  fun he => b.property.2.2.1 (Subtype.ext (LinearMap.range_eq_bot.mp he))

theorem part_fixed (b : Label B) {v : V} (hv : v ∈ part b) : b.val.val v = v := by
  obtain ⟨x,rfl⟩ := hv
  exact congrArg (fun T : B => T.val x) b.property.1.eq

theorem part_killed {a b : Label B} (hne : a ≠ b) : part b ≤ a.val.val.ker := by
  rintro _ ⟨x,rfl⟩
  exact congrArg (fun T : B => T.val x) (label_mul_eq_zero hne)

theorem part_proper {a b : Label B} (hne : a ≠ b) : part b ≠ ⊤ := by
  intro he
  have h := part_killed hne
  rw [he,top_le_iff,LinearMap.ker_eq_top] at h
  exact a.property.2.2.1 (Subtype.ext h)

theorem parts_span (B : Subalgebra F (End F V)) [Finite B] : (⨆ b : Label B, part b) = ⊤ := by
  apply top_unique
  intro v _
  have he (xs : List (Label B)) : (xs.map Subtype.val).sum.val v ∈ ⨆ b : Label B, part b := by
    induction xs with
    | nil => exact (⨆ b : Label B, part b).zero_mem
    | cons b xs ih =>
      rw [List.map_cons,List.sum_cons]
      exact Submodule.add_mem _ ((le_iSup part b) (show b.val.val v ∈ part b from ⟨v,rfl⟩)) ih
  obtain ⟨xs,hx⟩ := label_sum (1 : B) IsIdempotentElem.one (fun z => by rw [one_mul,mul_one])
  have h := he xs
  rw [hx] at h
  exact h

theorem parts_rank (B : Subalgebra F (End F V)) [Fintype (Label B)] [FiniteDimensional F V] :
    (∑ b : Label B, finrank F (part b)) ≤ finrank F V := by
  classical
  let t : (∀ b : Label B, part b) →ₗ[F] V := {
    toFun x := ∑ b, (x b).val
    map_add' x y := by simp [Finset.sum_add_distrib]
    map_smul' c x := by simp [Finset.smul_sum] }
  have he (x : ∀ b : Label B, part b) (a : Label B) : a.val.val (t x) = (x a).val := by
    change a.val.val (∑ b, (x b).val) = (x a).val
    rw [map_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (by
      intro b _ hb
      exact part_killed hb.symm (x b).property)]
    exact part_fixed a (x a).property
  have hi : Function.Injective t := fun x y h => funext fun a =>
    Subtype.ext ((he x a).symm.trans ((congrArg a.val.val h).trans (he y a)))
  rw [← Module.finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_injective hi

end GI.FiniteAlgebra.Solvable
