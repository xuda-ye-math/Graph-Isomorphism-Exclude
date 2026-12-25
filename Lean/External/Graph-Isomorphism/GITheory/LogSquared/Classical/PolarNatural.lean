module

public import GITheory.LogSquared.Classical.PolarRows

@[expose] public section

/-!
# The same sequence acts on every invariant subspace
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

variable {X : Type*} [AddCommGroup X] [Module K X]
    (ρ : ProjectiveRight K (omegaGroup Q) M) (σ : ProjectiveRight K (omegaGroup Q) X)
    (i : X →ₗ[K] M) (hi : ∀ g x, ρ.act g (i x) = i (σ.act g x))

include hi in
theorem Schedule.related (S : Schedule F Q) :
    List.Forall₂ (List.Forall₂ (fun a b => ∀ x, a (i x) = i (b x)))
      (S.rows l r ρ) (S.rows l r σ) := by
  induction S with
  | last => exact .nil
  | next B c h t m d tail ih =>
    rw [rows_next,rows_next]
    let j := B.H.comp (extend d)
    refine .cons ?_ (ih (ρ.comap j) (σ.comap j) (fun g => hi (j g)))
    unfold batch
    extract_lets
    exact tests_map ρ _ _ _ l r σ i hi

theorem Schedule.subspace [FiniteDimensional K M] [DecidableEq M] (S : Schedule F Q)
    (U : Submodule K M) (hu : Invariant ρ (MonoidHom.id _) U) (s : List U) :
    scan (S.rows l r ρ) (s.map U.subtype) =
      (scan (S.rows l r (restrict ρ (MonoidHom.id _) U hu)) s).map U.subtype := by
  apply scan_natural U.subtype U.subtype_injective
  exact S.related l r ρ _ U.subtype (fun _ _ => rfl)

end GI.LogSquared.Classical.Polar
