module

public import GITheory.Algebra.Finite.Scalar.Algebra

@[expose] public section

/-!
# A single scalar equation for subspace transport

The solutions to the linear condition `a U ≤ W` form a space of operators.
For equal dimensions every nonzero solution maps onto W. The nonzero
solutions for `U = W` form a subgroup of a cyclic group. Knowing its order
therefore gives a power map with exactly that subgroup as kernel.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module
open scoped IsMulCommutative

theorem cyclic_power_kernel {C : Type*} [CommGroup C] [Finite C] [IsCyclic C]
    (S : Subgroup C) : (powMonoidHom (α := C) (Nat.card S)).ker = S := by
  classical
  let _ := Fintype.ofFinite C
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · intro c hc
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c,hc⟩ : S)))
  · change Nat.card {x : C // x ^ Nat.card S = 1} ≤ Nat.card S
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le Nat.card_pos

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V) (U W : Submodule F V)

def carries : Submodule F ρ.operators where
  carrier := {a | ∀ v ∈ U, a.val v ∈ W}
  add_mem' ha hb v hv := W.add_mem (ha v hv) (hb v hv)
  zero_mem' _ _ := W.zero_mem
  smul_mem' c _ ha v hv := W.smul_mem c (ha v hv)

theorem mem_carries (a : ρ.operators) : a ∈ ρ.carries U W ↔ U.map a.val ≤ W := by
  rw [Submodule.map_le_iff_le_comap]
  rfl

variable [Scalar ρ]

def unitAction : LinearRight F ρ.operatorsˣ V where
  act a := a.val.val
  act_one _ := rfl
  act_mul a b v := by
    rw [mul_comm]
    rfl

def unitFix : Subgroup ρ.operatorsˣ := ρ.unitAction.subspaces.stabilizer U

omit [Scalar ρ] in
theorem map_dimension (g : G) : finrank F (U.map (ρ.act g)) = finrank F U :=
  (LinearEquiv.ofBijective _ (ρ.bijective g)).finrank_map_eq U

variable [Finite V]

theorem carries_iff (hd : finrank F U = finrank F W) (a : ρ.operatorsˣ) :
    a.val ∈ ρ.carries U W ↔ U.map a.val.val = W := by
  rw [ρ.mem_carries]
  refine ⟨fun h => Submodule.eq_of_le_of_finrank_le h ?_,fun he => he.le⟩
  exact (ρ.unitAction.map_dimension U a).trans hd |>.symm.le

theorem unitFix_iff (a : ρ.operatorsˣ) :
    a ∈ ρ.unitFix U ↔ a.val ∈ ρ.carries U U := (ρ.carries_iff U U rfl a).symm

theorem unitFix_card : Nat.card (ρ.unitFix U) = Nat.card (ρ.carries U U) - 1 := by
  classical
  let S := ρ.carries U U
  let _ := Fintype.ofFinite S
  let _ := (Finite.isField_of_domain ρ.operators).toField
  let e : ρ.unitFix U ≃ {x : S // x ≠ 0} := {
    toFun a := ⟨⟨a.val.val, (ρ.unitFix_iff U a.val).mp a.property⟩,
      fun he => a.val.ne_zero (congrArg Subtype.val he)⟩
    invFun x := ⟨Units.mk0 x.val.val (fun he => x.property (Subtype.ext he)),
      (ρ.unitFix_iff U _).mpr x.val.property⟩
    left_inv _ := Subtype.ext (Units.ext rfl)
    right_inv _ := rfl }
  rw [Nat.card_congr e]
  change Nat.card {x : S // ¬ x = 0} = Nat.card S - 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Nat.card_eq_fintype_card]

theorem scalar_iff (hd : finrank F U = finrank F W) (a : ρ.operatorsˣ)
    (ha : a.val ∈ ρ.carries U W) (g : G) :
    U.map (ρ.act g) = W ↔ ρ.character g ^ (Nat.card (ρ.carries U U) - 1) =
      a ^ (Nat.card (ρ.carries U U) - 1) := by
  have ha' := (ρ.carries_iff U W hd a).mp ha
  rw [← ρ.unitFix_card U]
  let h := powMonoidHom (α := ρ.operatorsˣ) (Nat.card (ρ.unitFix U))
  change ρ.unitAction.subspaces.act U (ρ.character g) = W ↔ h (ρ.character g) = h a
  rw [← mul_inv_eq_one (a := h (ρ.character g)) (b := h a), ← map_inv, ← map_mul, ← MonoidHom.mem_ker, cyclic_power_kernel,
    unitFix, RightAction.mem_stabilizer, RightAction.act_mul]
  rw [← ha']
  exact eq_comm.trans (ρ.unitAction.subspaces.act_eq_iff U _ a)

end GI.FiniteAlgebra.LinearRight
