module

public import GITheory.Auxiliary.Residue.Support

@[expose] public section

/-!
# Cardinalities of the label summands

The fixed submodules of the primitive central idempotents detect
nonzero components. Their cardinalities multiply under a direct sum
and are preserved by a module isomorphism. No splitting field or
choice of matrix blocks enters these tests.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Parts

open GI.FiniteAlgebra Module

variable {R : Type*} [Ring R]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def count (e : Label R) (M : Type*) [AddCommGroup M] [Module R M] :=
  Nat.card {x : M // e.val • x = x}

theorem pos [Finite M] (e : Label R) : 0 < count e M := by
  have : Nonempty {x : M // e.val • x = x} := ⟨⟨0,smul_zero _⟩⟩
  exact Nat.card_pos

theorem count_congr (f : M ≃ₗ[R] N) (e : Label R) : count e M = count e N := by
  refine Nat.card_congr (Equiv.subtypeEquiv f.toEquiv ?_)
  intro x
  change e.val • x = x ↔ e.val • f x = f x
  rw [← f.map_smul,f.injective.eq_iff]

theorem count_mul (e : Label R) : count e (M × N) = count e M * count e N := by
  unfold count
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight ?_).trans Equiv.subtypeProdEquivProd
  rintro ⟨x,y⟩
  rw [Prod.smul_mk,Prod.mk.injEq]

theorem large [Finite M] (e : Label R) :
    1 < count e M ↔ ∃ x : M, x ≠ 0 ∧ e.val • x = x := by
  unfold count
  rw [Finite.one_lt_card_iff_nontrivial]
  let z : {x : M // e.val • x = x} := ⟨0,smul_zero _⟩
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_ne z
    exact ⟨x.val,fun he => hx (Subtype.ext he),x.property⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨⟨⟨x,he⟩,z,fun h => hx (congrArg Subtype.val h)⟩⟩

theorem transfer [Finite R] [Finite M] [Finite N] (h : ∀ e : Label R, count e M = count e N)
    [Nontrivial M] : ∃ e : Label R, (∃ x : M, x ≠ 0 ∧ e.val • x = x) ∧
      (∃ y : N, y ≠ 0 ∧ e.val • y = y) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  obtain ⟨e,he⟩ := supported (R := R) hx
  exact ⟨e,he,(large e).mp (by rw [← h]; exact (large e).mpr he)⟩

end GI.Auxiliary.Residue.Parts
