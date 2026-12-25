module

public import GITheory.Group.Linear.Family.Basic

@[expose] public section

/-!
# Restriction and quotient of a commuting family
-/

namespace GI.Linear.Family.Invariant

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {s : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[K] V)}
    {U : Submodule K V} (hu : Invariant s f U)

open scoped Classical in
noncomputable def restrict (i : ι) : G i →* (U ≃ₗ[K] U) :=
  if hi : i ∈ s then {
    toFun g := (f i g).ofSubmodules U U (hu.map_eq hi g)
    map_one' := by
      apply LinearEquiv.ext
      intro x
      exact Subtype.ext (congrArg (fun e : V ≃ₗ[K] V => e x.val) (map_one (f i)))
    map_mul' g h := by
      apply LinearEquiv.ext
      intro x
      exact Subtype.ext (congrArg (fun e : V ≃ₗ[K] V => e x.val) (map_mul (f i) g h)) }
  else 1

open scoped Classical in
noncomputable def quotient (i : ι) : G i →* ((V ⧸ U) ≃ₗ[K] V ⧸ U) :=
  if hi : i ∈ s then {
    toFun g := Submodule.Quotient.equiv U U (f i g) (hu.map_eq hi g)
    map_one' := by
      apply LinearEquiv.ext
      intro y
      refine Submodule.Quotient.induction_on U y ?_
      intro x
      exact congrArg (fun e : V ≃ₗ[K] V => U.mkQ (e x)) (map_one (f i))
    map_mul' g h := by
      apply LinearEquiv.ext
      intro y
      refine Submodule.Quotient.induction_on U y ?_
      intro x
      exact congrArg (fun e : V ≃ₗ[K] V => U.mkQ (e x)) (map_mul (f i) g h) }
  else 1

theorem restrict_apply {i : ι} (hi : i ∈ s) (g : G i) (x : U) :
    (hu.restrict i g x).val = f i g x.val := by rw [restrict,dite_eq_left hi]; rfl

theorem quotient_apply {i : ι} (hi : i ∈ s) (g : G i) (x : V) :
    hu.quotient i g (U.mkQ x) = U.mkQ (f i g x) := by rw [quotient,dite_eq_left hi]; rfl

theorem restrict_commuting (hc : Commuting s f) : Commuting s hu.restrict := by
  intro i hi j hj hne g k x
  apply Subtype.ext
  rw [hu.restrict_apply hi,hu.restrict_apply hj,hu.restrict_apply hj,hu.restrict_apply hi]
  exact hc i hi j hj hne g k x.val

theorem quotient_commuting (hc : Commuting s f) : Commuting s hu.quotient := by
  intro i hi j hj hne g k y
  obtain ⟨x,rfl⟩ := U.mkQ_surjective y
  rw [hu.quotient_apply hj,hu.quotient_apply hi,hu.quotient_apply hi,hu.quotient_apply hj,
    hc i hi j hj hne]

end GI.Linear.Family.Invariant
