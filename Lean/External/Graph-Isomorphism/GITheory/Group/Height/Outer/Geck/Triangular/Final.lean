module

public import GITheory.Group.Height.Outer.Geck.Triangular.Cone
public import GITheory.Group.Height.Outer.Geck.Triangular.Direct
public import GITheory.Group.Height.Outer.Geck.Mixed.Relations

@[expose] public section

/-!
# Triangular decomposition and simple root spaces

Use the integral off-diagonal equations on the given lattice.
Together with `triangular_zero`, the spanning equality is a direct
sum decomposition over every field.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    (K : Type*) [Field K]

theorem lie_E_F_ne {i j : b.support} (hij : i ≠ j) : ⁅E K i,F K j⁆ = 0 :=
  lie_E_F_of_zero K (lie_e_f_ne hij)

theorem lie_E_F (i j : b.support) : ⁅E K i,F K j⁆ = if i = j then H K i else 0 := by
  rcases eq_or_ne i j with rfl|h
  · rw [ite_eq_left rfl,lie_E_F_same]
  · rw [ite_eq_right h,lie_E_F_ne K h]

variable (b) in
theorem triangular :
    (adjoint b K).toSubmodule =
      Submodule.span K (Set.range (H (b := b) K)) ⊔
      Submodule.span K {x | ∃ w i, nested (E (b := b) K) w i = x} ⊔
      Submodule.span K {x | ∃ w i, nested (F (b := b) K) w i = x} :=
  triangular_of_integral b K (fun _ _ h => lie_e_f_ne h)

variable {K} {A : Mat b K} {μ : M}

theorem adjoint_sign (ha : A ∈ adjoint b K) (hd : Homogeneous μ A) (hn : A ≠ 0) :
    μ ∈ rootCone b ∨ -μ ∈ rootCone b :=
  adjoint_sign_of_integral (fun _ _ h => lie_e_f_ne h) ha hd hn

theorem adjoint_simple {i : b.support} {n : ℕ}
    (ha : A ∈ adjoint b K) (hd : Homogeneous (n • P.root i) A) (hn : A ≠ 0) (hp : 0 < n) :
    n = 1 ∧ ∃ c : K, A = c • E K i :=
  adjoint_simple_of_integral (fun _ _ h => lie_e_f_ne h) ha hd hn hp

end GI.Geck.Bruhat
