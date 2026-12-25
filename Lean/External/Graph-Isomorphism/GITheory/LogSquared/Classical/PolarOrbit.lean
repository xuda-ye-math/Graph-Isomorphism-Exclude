module

public import GITheory.LogSquared.Classical.PolarBranch

@[expose] public section

/-!
# Transporting a short projective orbit through a restriction
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.FiniteAlgebra Natural Module Twist.Data
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M]

open Submodule
variable (ρ : ProjectiveRight K G M) (j : E →* G)
    {S : Submodule K M} (h : Invariant ρ j S)

omit [FiniteDimensional K M] in
theorem coset_cover [Finite G] {x : M} {n : ℕ}
    (hc : Covered (fun g => ρ.subspaces.act (K ∙ x) (j g)) n) :
    Covered (ρ.subspaces.act (K ∙ x)) (j.range.index * n) := by
  let _ := Fintype.ofFinite (G ⧸ j.range)
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  apply hc.branch (fun (u : G ⧸ j.range) y => ρ.subspaces.act y u.out⁻¹)
  intro g
  obtain ⟨u,a,ha⟩ := representatives j g
  refine ⟨u,a⁻¹,?_⟩
  rw [ha,map_inv,RightAction.act_mul]

theorem back [Finite G] {x : S} {n : ℕ}
    (hc : Covered ((restrict ρ j S h).subspaces.act (K ∙ x)) n) :
    Covered (ρ.subspaces.act (K ∙ x.val)) (j.range.index * n) := by
  apply coset_cover ρ j
  apply hc.pull (fun U => U.map S.subtype)
  intro g
  refine ⟨g,?_⟩
  change (K ∙ x.val).map (ρ.act (j g)).toLinearMap =
    ((K ∙ x).map ((restrict ρ j S h).act g).toLinearMap).map S.subtype
  rw [Submodule.map_span,Submodule.map_span,Set.image_singleton,Set.image_singleton,
    Submodule.map_span,Set.image_singleton]
  rfl

theorem paid {m q b d i : ℕ} (hm : 20 ≤ m)
    (hi : i ≤ q^(8*m + 36)) (hb : q^(m-8)*b ≤ d) : i*b^17 ≤ d^17 := by
  have hq : q^(8*m + 36) ≤ q^((m-8)*17) := by
    by_cases h : q = 0
    · rw [h,zero_pow (by omega : 8*m+36 ≠ 0)]
      exact Nat.zero_le _
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by omega)
  have h := Nat.pow_le_pow_left hb 17
  rw [mul_pow,← pow_mul] at h
  exact (Nat.mul_le_mul_right _ (hi.trans hq)).trans h

end GI.LogSquared.Classical.Polar
