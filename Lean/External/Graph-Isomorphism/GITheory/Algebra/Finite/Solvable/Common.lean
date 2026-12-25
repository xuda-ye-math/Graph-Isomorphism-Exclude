module

public import GITheory.Algebra.Finite.Solvable.Conjugation

@[expose] public section

/-!
# The common kernel of the Frobenius kernel

Choose a nonzero vector with maximal annihilator in the commuting
algebra. If an operator is nonzero on that vector, the image has the
same annihilator. A nilpotent operator cannot have this property.
-/

namespace GI.FiniteAlgebra.Solvable

open Module
open scoped IsMulCommutative

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (B : Subalgebra F (End F V)) (p : ℕ)

def common : Submodule F V where
  carrier := {v | ∀ b : B, b^p = 0 → b.val v = 0}
  zero_mem' b _ := map_zero _
  add_mem' hx hy b hb := by rw [map_add,hx b hb,hy b hb,add_zero]
  smul_mem' c v hv b hb := by rw [map_smul,hv b hb,smul_zero]

theorem common_stable (ρ : LinearRight F G V) (h : ρ.Normalizes B) :
    ρ.Stable (common B p) := by
  have ht (g : G) : ρ.subspaces.act (common B p) g ≤ common B p := by
    rintro _ ⟨v,hv,rfl⟩ b hb
    let T := ρ.onAlgebra h g⁻¹ b
    have he := hv T (by rw [show T = _ from rfl,← map_pow,hb,map_zero])
    change ρ.act g⁻¹ (b.val (ρ.act g⁻¹⁻¹ v)) = 0 at he
    rw [inv_inv] at he
    exact (ρ.bijective g⁻¹).1 (he.trans (map_zero _).symm)
  intro g
  apply le_antisymm (ht g)
  have hh : ρ.subspaces.act (ρ.subspaces.act (common B p) g⁻¹) g ≤
      ρ.subspaces.act (common B p) g := Submodule.map_mono (ht g⁻¹)
  rwa [RightAction.inv_act] at hh

theorem common_proper [Fact p.Prime] [IsMulCommutative B] (h : ¬ IsReduced B) : common B p ≠ ⊤ := by
  intro he
  apply h
  apply reduced_of_ker (A := B) (p := p)
  intro b hb
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have hv : v ∈ common B p := he.symm ▸ Submodule.mem_top
  exact hv b hb

theorem common_nonzero [Finite V] [Nontrivial V] [IsMulCommutative B] : common B p ≠ ⊥ := by
  let ann (v : V) := {b : B | b.val v = 0}
  let s := ann '' {v | v ≠ 0}
  have hs : s.Finite := (Set.toFinite _).image ann
  obtain ⟨w,hw⟩ := exists_ne (0 : V)
  obtain ⟨_,⟨v,hv,rfl⟩,hmax⟩ := hs.exists_maximal ⟨ann w,⟨w,hw,rfl⟩⟩
  have hx : v ∈ common B p := by
    intro b hb
    by_contra hn
    have hle : ann v ≤ ann (b.val v) := by
      intro c hc
      change c.val (b.val v) = 0
      rw [← mul_apply_eq_comp,setLike_mul_comm c.property b.property,mul_apply_eq_comp,
        show c.val v = 0 from hc,map_zero]
    have hh : ann (b.val v) ≤ ann v := hmax ⟨_,hn,rfl⟩ hle
    have hpow (k : ℕ) (hk : b^k ∈ ann v) : (1 : B) ∈ ann v := by
      induction k with
      | zero => rwa [pow_zero] at hk
      | succ k ih =>
        rw [pow_succ] at hk
        exact ih (hh hk)
    exact hv (hpow p (by rw [hb]; exact LinearMap.zero_apply _))
  exact fun he => hv (show v ∈ (⊥ : Submodule F V) from he ▸ hx)

end GI.FiniteAlgebra.Solvable
