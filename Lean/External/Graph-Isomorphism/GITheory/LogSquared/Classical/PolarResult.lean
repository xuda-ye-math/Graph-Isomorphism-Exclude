module

public import GITheory.LogSquared.Classical.PolarNatural

@[expose] public section

/-!
# Correctness predicate for the surviving vector list
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.FiniteAlgebra Natural
variable [Finite F] [Finite W]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [DecidableEq F]
    (l : Dual (ZMod p) F) (r : List (F × F))
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

open Submodule
attribute [local instance] finiteAut
variable [FiniteDimensional K M] [Nontrivial M] [DecidableEq M]
    (ρ : ProjectiveRight K (omegaGroup Q) M)
    (hl : l 1 = 1) (hp : (p : K) ≠ 0)
    (hall : ∀ a, a ≠ 0 → a ∈ r) (hn : ∀ a ∈ r, a ≠ 0)

set_option exponentiation.threshold 400

structure Result (q : ℕ) (σ : ProjectiveRight K G M) (s : List M) : Prop where
  exists_ne : ∃ x ∈ s, x ≠ 0
  bound : ∀ x ∈ s, Covered (σ.subspaces.act (K ∙ x)) ((finrank K M)^17*q^361)

omit [DecidableEq M] [DecidableEq F] in
theorem last_list {s : List M} (hs : Spans K s) (hd : finrank F W ≤ 19) :
    Result (Nat.card F) ρ s := by
  let _ := Fintype.ofFinite (omegaGroup Q)
  refine ⟨hs.nonzero,fun _ _ => (Covered.all _).mono ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective (into Q) into_inj).trans
    ((small_order Q hd).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos finrank_pos)))

omit [DecidableEq M] [DecidableEq F] in
theorem inactive_list {s : List M} (hs : Spans K s) (hq : Q.polarBilin.Nondegenerate)
    (he : Erases (scalars ρ (MonoidHom.id _))) : Result (Nat.card F) ρ s := by
  refine ⟨hs.nonzero,fun x _ => ?_⟩
  let N := scalars ρ (MonoidHom.id _)
  have h := coset_cover ρ N.subtype (x := x)
    (Covered.singleton (K ∙ x) (fixed_line ρ x))
  rw [Subgroup.range_subtype,mul_one] at h
  refine h.mono ((erased hq he).trans ?_)
  exact (Nat.pow_le_pow_right Nat.card_pos (by decide : 36 ≤ 361)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos finrank_pos))

omit [Nontrivial M] [DecidableEq M] in
theorem result_up [Finite G] {σ : ProjectiveRight K G M} {j : E →* G}
    {U : Submodule K M} {hu : Invariant σ j U} {s : List U} {q : ℕ}
    (h : Result q (restrict σ j U hu) s)
    (hi : j.range.index * (finrank K U)^17 ≤ (finrank K M)^17) :
    Result q σ (s.map U.subtype) := by
  obtain ⟨x,hx,he⟩ := h.exists_ne
  refine ⟨⟨x.val,List.mem_map_of_mem hx,fun hz => he (Subtype.ext hz)⟩,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  apply (back σ j hu (h.bound z hz)).mono
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hi

end GI.LogSquared.Classical.Polar
