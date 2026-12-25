module

public import GITheory.Algebra.Finite.FlagTest
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# One more fixed direction in a modular p-group representation

The zero vector is a fixed point in every quotient. In a nonzero quotient
the number of fixed points is divisible by the characteristic, giving a
second fixed point. To recognize a fixed vector it suffices to impose the
equations for the given generators.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : LinearRight K G V) (U : Submodule K V)

def Stable : Prop := ∀ g, ρ.subspaces.act U g = U

variable (hU : ρ.Stable U)

def quotient : LinearRight K G (V ⧸ U) where
  act g := U.mapQ U (ρ.act g) (Submodule.map_le_iff_le_comap.mp (hU g).le)
  act_one x := by
    obtain ⟨v,rfl⟩ := U.mkQ_surjective x
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, ρ.act_one]
  act_mul g h x := by
    obtain ⟨v,rfl⟩ := U.mkQ_surjective x
    simp only [Submodule.mkQ_apply, Submodule.mapQ_apply, ρ.act_mul]

@[instance_reducible] def leftAction : MulAction G V where
  smul g v := ρ.act g⁻¹ v
  one_smul v := by change ρ.act (1 : G)⁻¹ v = v; rw [inv_one, ρ.act_one]
  mul_smul g h v := by
    change ρ.act (g*h)⁻¹ v = ρ.act g⁻¹ (ρ.act h⁻¹ v)
    rw [mul_inv_rev, ρ.act_mul]

theorem fixed_iff (v : V) (g : G) :
    (ρ.quotient U hU).vectors.act (U.mkQ v) g = U.mkQ v ↔ ρ.act g v - v ∈ U :=
  Submodule.Quotient.eq U

include hU in
theorem generators_fixed (s : List G) (hs : listGroup s = ⊤) (v : V)
    (h : ∀ g ∈ s, ρ.act g v - v ∈ U) : ∀ g, ρ.act g v - v ∈ U := by
  have hle : listGroup s ≤ (ρ.quotient U hU).vectors.stabilizer (U.mkQ v) :=
    (Subgroup.closure_le _).mpr (fun g hg => (ρ.fixed_iff U hU v g).mpr (h g hg))
  rw [hs] at hle
  exact fun g => (ρ.fixed_iff U hU v g).mp (hle (Subgroup.mem_top g))

include hU in
theorem exists_fixed_mod [Finite K] [FiniteDimensional K V] {p : ℕ} [Fact p.Prime]
    (hg : IsPGroup p G) (hp : p ∣ Nat.card K) (hne : U ≠ ⊤) :
    ∃ v ∉ U, ∀ g, ρ.act g v - v ∈ U := by
  have : Finite (V ⧸ U) := Module.finite_of_finite K
  have : Nontrivial (V ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hne
  let τ := ρ.quotient U hU
  let := τ.leftAction
  have hd : p ∣ Nat.card (V ⧸ U) := by
    rw [Module.natCard_eq_pow_finrank (K := K)]
    exact hp.trans (dvd_pow_self _ finrank_pos.ne')
  have h₀ : (0 : V ⧸ U) ∈ MulAction.fixedPoints G (V ⧸ U) :=
    MulAction.mem_fixedPoints.mpr (fun g => map_zero (τ.act g⁻¹))
  obtain ⟨x,hx,hne'⟩ := hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hd h₀
  obtain ⟨v,rfl⟩ := U.mkQ_surjective x
  refine ⟨v, fun hv => hne' ((Submodule.Quotient.mk_eq_zero U).mpr hv).symm, fun g => ?_⟩
  apply (ρ.fixed_iff U hU v g).mp
  have he : τ.act (g⁻¹)⁻¹ (U.mkQ v) = U.mkQ v := MulAction.mem_fixedPoints.mp hx g⁻¹
  rw [inv_inv] at he
  exact he

include hU in
theorem stable_adjoin (v : V) (hv : ∀ g, ρ.act g v - v ∈ U) :
    ρ.Stable (Submodule.span K {v} ⊔ U) := by
  let W := Submodule.span K {v} ⊔ U
  have hle (g : G) : ρ.subspaces.act W g ≤ W := by
    rw [show W = _ from rfl, subspaces_act, Submodule.map_sup,
      ← subspaces_act ρ U, hU g, Submodule.map_span, Set.image_singleton]
    apply sup_le _ le_sup_right
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup.mpr ⟨v, Submodule.mem_span_singleton_self _, _, hv g,
      add_sub_cancel _ _⟩
  intro g
  apply le_antisymm (hle g)
  have h : ρ.subspaces.act (ρ.subspaces.act W g⁻¹) g ≤ ρ.subspaces.act W g :=
    Submodule.map_mono (hle g⁻¹)
  rwa [RightAction.inv_act] at h

end GI.FiniteAlgebra.LinearRight
