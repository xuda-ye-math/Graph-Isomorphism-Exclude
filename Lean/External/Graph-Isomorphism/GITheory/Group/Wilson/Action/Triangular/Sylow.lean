module

public import GITheory.Group.Wilson.Action.Triangular.Datum
public import GITheory.Group.Height.Outer.Opposite.Sylow

@[expose] public section

/-!
# The large Ree Sylow subgroup and automorphisms of the pair

Given the Bruhat laws and generation, the normalizer formula makes
the positive subgroup Sylow. The torus has odd order, so restoring
the pair by inner automorphisms suffices to reach every outer class.
-/

namespace GI.Wilson

open GI.Height.OuterBudget.Opposite

variable {F : Type*} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F}

theorem torus_coprime (τ : F ≃+* F) : ¬ 2 ∣ Nat.card (H τ) := by
  have hp : 2 ∣ Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff F 2 _).mp (Nat.cast_card_eq_zero F)
  have hn : 0 < Nat.card F := Nat.card_pos
  rw [H_card]
  intro hd
  have := Nat.prime_two.dvd_of_dvd_pow hd
  omega

variable (hτ : Twist τ)

theorem positive_sylow_of_normalizer
    (hn : Subgroup.normalizer (positive hτ : Set (group τ)) = positive hτ ⊔ H τ) :
    ∃ S : Sylow 2 (group τ), S.toSubgroup = positive hτ := by
  have := finite (group τ)
  exact sylow_of_complement (positive_isPGroup hτ) (torus_coprime τ) hn

theorem datum_sylow (h : (datum hτ).Laws) (gen : (datum hτ).Generated) :
    ∃ S : Sylow 2 (group τ), S.toSubgroup = positive hτ :=
  positive_sylow_of_normalizer hτ (datum_normalizer hτ h gen)

theorem normalize_pair_of_normalizer
    (hn : Subgroup.normalizer (positive hτ : Set (group τ)) = positive hτ ⊔ H τ)
    (a : MulAut (group τ)) :
    ∃ t : group τ, MulAut.conj t * a ∈ pair (positive hτ) (H τ) := by
  have := finite (group τ)
  have := H_abelian τ
  exact normalize_torus (positive_isPGroup hτ) (torus_coprime τ) hn a

theorem datum_pair_onto (h : (datum hτ).Laws) (gen : (datum hτ).Generated) :
    Function.Surjective (project (positive hτ) (H τ)) :=
  project_onto (normalize_pair_of_normalizer hτ (datum_normalizer hτ h gen))

end GI.Wilson
