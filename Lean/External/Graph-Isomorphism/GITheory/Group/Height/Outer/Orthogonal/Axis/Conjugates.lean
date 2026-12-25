module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Faithfulness on the conjugates of a nonnormal subgroup

An automorphism fixing every conjugate of a subgroup moves each
element by an element of the normal core of the normalizer. In a
simple group a proper normalizer has trivial core.
-/

namespace GI.Height.OuterBudget.Quad

open Subgroup
open scoped Pointwise

variable {T : Type*} [Group T]

theorem map_conj (a : MulAut T) (X : Subgroup T) (g : T) :
    (X.map (MulAut.conj g).toMonoidHom).map a.toMonoidHom =
      (X.map a.toMonoidHom).map (MulAut.conj (a g)).toMonoidHom := by
  have he : a.toMonoidHom.comp (MulAut.conj g).toMonoidHom =
      (MulAut.conj (a g)).toMonoidHom.comp a.toMonoidHom := by
    ext t
    change a (g * t * g⁻¹) = a g * a t * (a g)⁻¹
    rw [map_mul,map_mul,map_inv]
  rw [Subgroup.map_map,he,Subgroup.map_map]

theorem fixed_conjugates [IsSimpleGroup T] (X : Subgroup T)
    (hn : normalizer (X : Set T) ≠ ⊤) (a : MulAut T)
    (ha : X.map a.toMonoidHom = X)
    (h : ∀ g : T, (X.map (MulAut.conj g).toMonoidHom).map a.toMonoidHom =
      X.map (MulAut.conj g).toMonoidHom) : a = 1 := by
  let M := normalizer (X : Set T)
  have hc : M.normalCore = ⊥ :=
    M.normalCore_normal.eq_bot_or_eq_top.resolve_right fun e =>
      hn (top_unique (e ▸ M.normalCore_le))
  have he (g : T) : g⁻¹ * a g ∈ M := by
    have hg := h g
    rw [map_conj,ha] at hg
    apply mem_normalizer_iff_map_conj_eq.mpr
    rw [map_mul,map_inv]
    change ((MulAut.conj g)⁻¹ * MulAut.conj (a g)) • X = X
    rw [mul_smul,inv_smul_eq_iff]
    exact hg
  apply MulEquiv.ext
  intro x
  have hm : x⁻¹ * a x ∈ M.normalCore := by
    intro y
    have hy := M.mul_mem (he (x*y⁻¹)) (M.inv_mem (he y⁻¹))
    rw [map_mul] at hy
    convert hy using 1
    group
  rw [hc,mem_bot,inv_mul_eq_one] at hm
  exact hm.symm

end GI.Height.OuterBudget.Quad
