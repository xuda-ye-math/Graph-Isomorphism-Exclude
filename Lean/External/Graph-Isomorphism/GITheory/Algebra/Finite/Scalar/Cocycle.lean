module

public import GITheory.Algebra.Finite.Scalar.Algebra
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public section

/-!
# The translation part of an irreducible commuting action

The commutator subgroup acts by translations. In the prime-field case
these translations form an invariant subspace, hence are all translations
or all trivial. In the second case one nonidentity linear part converts
the affine problem into a linear vector problem.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module
open scoped commutatorElement IsMulCommutative

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V) (f : G → V) (hf : ρ.Cocycle f)

include hf

theorem cocycle_fiber (u g : G) : f (g * u⁻¹) = 0 ↔ f g = f u := by
  have he := hf (g * u⁻¹) u
  rw [inv_mul_cancel_right] at he
  rw [he,add_eq_right]
  exact ⟨fun h => by rw [h,map_zero],fun h => (ρ.bijective u).1 (h.trans (map_zero _).symm)⟩

def cocycleKernel : Subgroup G where
  carrier := {g | f g = 0}
  one_mem' := ρ.cocycle_one f hf
  mul_mem' {g h} hg hh := by
    change f g = 0 at hg
    change f h = 0 at hh
    change f (g*h) = 0
    rw [hf g h,hg,hh,map_zero,add_zero]
  inv_mem' {g} hg := by
    rw [show g⁻¹ = 1 * g⁻¹ from (one_mul _).symm]
    exact (ρ.cocycle_fiber f hf _ _).mpr ((ρ.cocycle_one f hf).trans (Eq.symm hg))

theorem mem_cocycleKernel (g : G) : g ∈ ρ.cocycleKernel f hf ↔ f g = 0 := Iff.rfl

variable [Scalar ρ]

omit hf in
theorem commutator_linear {n : G} (hn : n ∈ commutator G) :
    ρ.act n = 1 :=
  congrArg (fun b : ρ.operatorsˣ => b.val.val)
    (show ρ.character n = 1 from Group.Abelianization.commutator_le_ker ρ.character hn)

theorem translation_mul (g : G) {n : G} (hn : n ∈ commutator G) :
    f (g*n) = f g + f n := by rw [hf,ρ.commutator_linear hn,one_apply_eq_self]

theorem translation_conj (g : G) {n : G} (hn : n ∈ commutator G) :
    f (g⁻¹ * n * g) = ρ.act g (f n) := by
  have he := hf g⁻¹ g
  rw [inv_mul_cancel,ρ.cocycle_one f hf] at he
  rw [hf,ρ.translation_mul f hf _ hn,map_add,add_right_comm,← he,zero_add]

theorem principal_iff (hz : ∀ n ∈ commutator G, f n = 0) (a : G)
    (ha : ρ.act a ≠ 1) (g : G) (v : V) :
    f g = v ↔ ρ.act g (f a) = (ρ.act a - (1 : End F V)) v + f a := by
  have he : f (g*a) = f (a*g) := by
    apply (ρ.cocycle_fiber f hf _ _).mp
    rw [mul_inv_rev,← mul_assoc,← commutatorElement_def]
    exact hz _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  rw [hf,hf] at he
  let T : ρ.operators := (⟨ρ.act a,ρ.act_mem a⟩ : ρ.operators) - 1
  have hi : Function.Injective T.val :=
    ρ.operators_injective T (sub_ne_zero.mpr fun h => ha (congrArg Subtype.val h))
  have ht : ρ.act g (f a) = T.val (f g) + f a := by
    change ρ.act g (f a) = ρ.act a (f g) - f g + f a
    rw [sub_add_eq_add_sub,eq_sub_iff_add_eq]
    exact he.symm
  rw [ht,add_left_inj]
  exact hi.eq_iff.symm

end GI.FiniteAlgebra.LinearRight

namespace GI.FiniteAlgebra.LinearRight

variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]
  (ρ : LinearRight (ZMod p) G V) [Scalar ρ] (f : G → V) (hf : ρ.Cocycle f)

def translationSpace : Submodule (ZMod p) V where
  carrier := {v | ∃ n ∈ commutator G, f n = v}
  zero_mem' := ⟨1,Subgroup.one_mem _,ρ.cocycle_one f hf⟩
  add_mem' := by
    rintro _ _ ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    exact ⟨n*m,(commutator G).mul_mem hn hm,ρ.translation_mul f hf n hm⟩
  smul_mem' := by
    rintro c _ ⟨n,hn,rfl⟩
    refine ⟨n ^ c.val,(commutator G).pow_mem hn _,?_⟩
    conv_rhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    induction c.val with
    | zero => rw [pow_zero,ρ.cocycle_one f hf,zero_smul]
    | succ k ih => rw [pow_succ,ρ.translation_mul f hf _ hn,ih,add_smul,one_smul]

include hf in
theorem all_translations {n : G} (hn : n ∈ commutator G) (h : f n ≠ 0) (v : V) :
    ∃ b ∈ commutator G, f b = v := by
  have hu : ρ.translationSpace f hf = ⊤ := by
    apply Or.resolve_left (Scalar.simple (ρ := ρ) _ ?_)
    · intro he
      have hm : f n ∈ ρ.translationSpace f hf := ⟨n,hn,rfl⟩
      rw [he] at hm
      exact h hm
    intro g
    rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨g⁻¹*b*g,Subgroup.Normal.conj_mem' inferInstance _ hb _,ρ.translation_conj f hf _ hb⟩
  change v ∈ ρ.translationSpace f hf
  rw [hu]
  exact Submodule.mem_top

end GI.FiniteAlgebra.LinearRight
