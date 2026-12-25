module

public import GITheory.Group.Affine.Automorphisms
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

/-!
# Logarithmic multiplicity of nonabelian simple factors in affine groups

A finite nontrivial perfect group is not a p-group. A prime dividing
its Sylow index supplies a nondefining prime. The conclusion applies
to every section whose order divides the order of the ambient group.
No assumption about automorphisms of simple groups is needed.
-/

namespace GI

namespace Affine

variable {T ι G : Type*} [Group T] [Group G] [Finite T] [Nontrivial T]
    [Group.IsPerfect T] [Finite ι] [Finite G]

theorem prime_outside (T : Type*) [Group T] [Finite T] [Nontrivial T] [Group.IsPerfect T]
    {p : ℕ} (hp : p.Prime) : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ ℓ ∣ Nat.card T := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow p T))
  have hn : (P : Subgroup T).index ≠ 1 := by
    intro he
    have hP := P.isPGroup
    rw [Subgroup.index_eq_one.mp he] at hP
    have := (hP.of_equiv Subgroup.topEquiv).isNilpotent
    exact Group.IsPerfect.not_isSolvable T inferInstance
  obtain ⟨ℓ,hℓ,hd⟩ := Nat.exists_prime_and_dvd hn
  exact ⟨ℓ,hℓ,fun he => P.not_dvd_index (he ▸ hd),hd.trans (P : Subgroup T).index_dvd_card⟩

theorem power_multiplicity {p b : ℕ} (hp : p.Prime)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → (Nat.card G).factorization ℓ ≤ b)
    (hd : Nat.card (ι → T) ∣ Nat.card G) : Nat.card ι ≤ b := by
  obtain ⟨ℓ,hℓ,hne,hdiv⟩ := prime_outside T hp
  rw [Nat.card_fun] at hd
  have hv := valuation_mono (ℓ := ℓ) Nat.card_pos ((pow_dvd_pow_of_dvd hdiv (Nat.card ι)).trans hd)
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hℓ.factorization_self,mul_one] at hv
  exact hv.trans (h ℓ hℓ hne)

end Affine

namespace RightAction.Primitive

variable {G X T ι : Type*} [Group G] [Finite G] [Group T] [Finite T] [Nontrivial T]
    [Group.IsPerfect T] [Finite ι] {M : Subgroup G} [M.Normal] [IsMulCommutative M]
    {ρ : RightAction G X}

theorem affine_multiplicity (h : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    (hne : M ≠ ⊥) (hd : Nat.card (ι → T) ∣ Nat.card G) :
    Nat.card ι ≤ 3 * Nat.clog 2 (Nat.card X) := by
  obtain ⟨_,hp,hv⟩ := h.affine_valuation hf hne
  exact Affine.power_multiplicity hp hv hd

end RightAction.Primitive

end GI
