module

public import GITheory.Group.Affine.Summands.Translations

@[expose] public section

/-!
# Recovering affine coordinates from the action on a base point
-/

namespace GI.Affine

open scoped IsMulCommutative

variable {G X : Type} [Group G] [DecidableEq X] {M : Subgroup G} [M.Normal]
    [IsMulCommutative M] (φ : G →* Equiv.Perm X) (a : X) (pts : List M)
    (hpts : ∀ x, x ∈ pts) (hf : Function.Injective φ)
    (ht : ((RightAction.ofPerm φ).comap M.subtype).Transitive)

include ht hpts in
omit [M.Normal] [IsMulCommutative M] in
theorem shift_found (g : G) :
    (pts.find? (fun x => decide (φ x.val a = φ g a))).isSome := by
  obtain ⟨u,hu⟩ := ht a (φ g a)
  apply List.find?_isSome.mpr
  refine ⟨u⁻¹,hpts _,decide_eq_true ?_⟩
  rw [Subgroup.coe_inv,map_inv]
  exact hu

def shift (g : G) : M :=
  (pts.find? (fun x => decide (φ x.val a = φ g a))).get (shift_found φ a pts hpts ht g)

omit [M.Normal] [IsMulCommutative M] in
theorem shift_at (g : G) : φ (shift φ a pts hpts ht g).val a = φ g a :=
  by
    have he := List.find?_some (Option.get_mem (shift_found φ a pts hpts ht g))
    exact of_decide_eq_true he

include hf in
theorem shift_mul (g k : G) :
    shift φ a pts hpts ht (g*k) =
      shift φ a pts hpts ht g * MulAut.conjNormal g (shift φ a pts hpts ht k) := by
  apply unique_at φ a hf ht
  rw [shift_at,map_mul,Equiv.Perm.mul_apply,mul_comm (shift φ a pts hpts ht g) _,Subgroup.coe_mul,MulAut.conjNormal_apply,
    map_mul,Equiv.Perm.mul_apply,shift_at,map_mul,map_inv,Equiv.Perm.mul_apply,
    Equiv.Perm.inv_eq_iff_eq.mpr rfl,map_mul,Equiv.Perm.mul_apply,shift_at]

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive M)]
    (hk : (representation M p).ker = M)

def chart : Chart G (representation M p).range where
  linear := (representation M p).rangeRestrict
  shift g := Additive.ofMul (shift φ a pts hpts ht g)
  cocycle g k := congrArg Additive.ofMul (shift_mul φ a pts hpts hf ht g k)
  faithful := by
    intro g hg hs
    have hm : g ∈ M := hk ▸ (MonoidHom.mem_ker.mpr (congrArg Subtype.val hg))
    have he := shift_at φ a pts hpts ht g
    rw [show shift φ a pts hpts ht g = 1 from congrArg Additive.toMul hs] at he
    exact congrArg Subtype.val (unique_at φ a hf ht ⟨g,hm⟩ 1 he.symm)

end GI.Affine
