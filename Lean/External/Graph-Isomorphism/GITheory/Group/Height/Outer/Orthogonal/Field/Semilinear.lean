module

public import GITheory.Group.Height.Outer.Orthogonal.Field.Chart
public import GITheory.Group.Height.Outer.Orthogonal.Field.Ratio
public import GITheory.Group.Height.Outer.Orthogonal.Field.Small

@[expose] public section

/-!
# A semilinear similarity for every ordered stabilizer element

In dimension at least three the singular cone determines the multiplier.
For an anisotropic complement the inversion formula determines it on
all nonzero vectors simultaneously.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))

include hq in
theorem semilinear (hsize : 16 < Nat.card F ∨ 5 ≤ Module.finrank F Z)
    (a : pair hr q) :
    ∃ σ : RingAut F, ∃ m : F, m ≠ 0 ∧
      (∀ (c : F) (x : Z), coord hr q hk a (c • x) = σ c • coord hr q hk a x) ∧
      (∀ x, R (coord hr q hk a x) = m * σ (R x)) := by
  by_cases hd : 3 ≤ Module.finrank F Z
  · exact semilinear_isotropic hr q hq hk hd hsize a
  have hsmall := lt_of_not_ge hd
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  let _ : Nontrivial Z := Module.finrank_pos_iff.mp hr.nontrivial
  obtain ⟨σ,hσ⟩ := small_field_action hr q hq hk hsmall (by omega) a
  obtain ⟨L,M,h⟩ := inversion_formula hr q hq hk a
  obtain ⟨m,hm,he⟩ := inversion_ratio (small_anisotropic hr hsmall) _ σ hσ L M h
  exact ⟨σ,m,hm,hσ,he⟩

end GI.Height.OuterBudget.Quad
