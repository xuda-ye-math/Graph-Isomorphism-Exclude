module

public import GITheory.Group.Linear.PrimePart.Kernel
public import GITheory.Group.Linear.Solvable
public import GITheory.Group.Abelian.Divisibility

@[expose] public section

/-!
# The abelian composition factors away from the characteristic

For any finite linear group in characteristic p, even a reducible
one, the prime-to-p part of its abelian factor product is at most
the thirteenth power of the module size. Only the defining prime can
require a further estimate.
-/

namespace GI.Linear.PrimePart

variable {K : Type*} [Field K] [Finite K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

theorem solvable (V : Type*) [AddCommGroup V] [Module K V] [Finite V]
    (H : Subgroup (V ≃ₗ[K] V)) [Group.IsSolvable H] :
    ordCompl[p] (Nat.card H) ≤ Nat.card V ^ 13 := by
  rcases subsingleton_or_nontrivial V with h|h
  · have : Subsingleton H :=
      ⟨fun x y => Subtype.ext (LinearEquiv.ext fun a => Subsingleton.elim _ _)⟩
    exact (Nat.ordCompl_le _ _).trans (by rw [Nat.card_unique]; exact Nat.one_le_pow _ _ Nat.card_pos)
  by_cases hi : Irreducible H.subtype
  · have hc := solvable_irreducible V H hi
    rw [abelianOrder.of_solvable] at hc
    exact (Nat.ordCompl_le _ _).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hc)
  have hn : ¬ ∀ U : Submodule K V, (∀ g : H, ∀ x ∈ U, g.val x ∈ U) → U = ⊥ ∨ U = ⊤ :=
    fun hall => hi ⟨h,hall⟩
  push Not at hn
  obtain ⟨U,hu,hb,ht⟩ := hn
  have hU : Family.Invariant (G := fun _ : Unit => H) Finset.univ (fun _ => H.subtype) U :=
    fun _ _ => hu
  have : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hb
  have : Nontrivial (V ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr ht
  have hc : Nat.card V = Nat.card (V ⧸ U) * Nat.card U :=
    U.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
  have hs : Nat.card U < Nat.card V := by
    rw [hc]
    simpa using Nat.mul_lt_mul_of_pos_right (Finite.one_lt_card (α := V ⧸ U))
      (Nat.card_pos (α := U))
  have hq : Nat.card (V ⧸ U) < Nat.card V := by
    rw [hc]
    simpa using Nat.mul_lt_mul_of_pos_left (Finite.one_lt_card (α := U))
      (Nat.card_pos (α := V ⧸ U))
  have : Group.IsSolvable (hU.restrict ()).range :=
    Group.isSolvable_of_surjective (hU.restrict ()).rangeRestrict_surjective
  have : Group.IsSolvable (hU.quotient ()).range :=
    Group.isSolvable_of_surjective (hU.quotient ()).rangeRestrict_surjective
  refine (Nat.le_of_dvd (Nat.mul_pos (Nat.ordCompl_pos p Nat.card_pos.ne')
    (Nat.ordCompl_pos p Nat.card_pos.ne')) (split hU)).trans ?_
  rw [hc,mul_pow,mul_comm (Nat.card (V ⧸ U) ^ 13)]
  exact Nat.mul_le_mul (solvable U (hU.restrict ()).range)
    (solvable (V ⧸ U) (hU.quotient ()).range)
termination_by Nat.card V

variable {V : Type*} [AddCommGroup V] [Module K V] [Finite V]

theorem bound (H : Subgroup (V ≃ₗ[K] V)) :
    ordCompl[p] (abelianOrder H) ≤ Nat.card V ^ 13 := by
  obtain ⟨L,hs,hd⟩ := abelianOrder.dvd_solvable H
  have : Group.IsSolvable (L.map H.subtype) :=
    Group.isSolvable_of_surjective (H.subtype.subgroupMap_surjective L)
  have h := solvable p V (L.map H.subtype)
  rw [Subgroup.card_map_of_injective H.subtype_injective] at h
  exact (Nat.le_of_dvd (Nat.ordCompl_pos p Nat.card_pos.ne')
    (Nat.ordCompl_dvd_ordCompl_of_dvd hd p)).trans h

theorem reduce (H : Subgroup (V ≃ₗ[K] V)) (c : ℕ)
    (hc : ordProj[p] (abelianOrder H) ≤ Nat.card V ^ c) :
    abelianOrder H ≤ Nat.card V ^ (c + 13) := by
  rw [pow_add]
  exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm.le.trans (Nat.mul_le_mul hc (bound p H))

end GI.Linear.PrimePart
