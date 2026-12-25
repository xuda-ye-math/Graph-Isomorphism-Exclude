module

public import GITheory.Table.Label.FactorAction

@[expose] public section

/-!
# Automorphisms between moving factors

For a factor carried to a different index, the reverse coordinate map
of the inverse element gives a two-sided inverse. The moving maps
compose in the order of a right action on tagged points.
-/

namespace GI.Tables.Label.Factors

open GI.Simple

variable {H T : Type} [Group H] [Group T] {a : ℕ}
    [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T]
    (δ : H →* MulAut (Fin a → T)) (t : T) (ht : t ≠ 1)

def transport (i : Fin a) (g : H) : MulAut T where
  toFun := entry δ t i g
  invFun := entry δ t (target δ t i g) g⁻¹
  left_inv x := by
    have he := entry_mul δ t ht i g g⁻¹ x
    rw [mul_inv_cancel,entry_one δ t ht] at he
    exact he.symm
  right_inv x := by
    have he := entry_mul δ t ht (target δ t i g) g⁻¹ g x
    have hf : target δ t (target δ t i g) g⁻¹ = i := (parents δ t ht).act_inv i g
    rw [inv_mul_cancel,entry_one δ t ht,hf] at he
    exact he.symm
  map_mul' := map_mul _

theorem transport_mul (i : Fin a) (g h : H) :
    transport δ t ht i (g * h) =
      transport δ t ht (target δ t i g) h * transport δ t ht i g :=
  MulEquiv.ext (entry_mul δ t ht i g h)

theorem transport_one (i : Fin a) : transport δ t ht i 1 = 1 :=
  MulEquiv.ext (entry_one δ t ht i)

theorem single_image (i : Fin a) (g : H) (x : T) :
    δ g⁻¹ (single i x) = single (target δ t i g) (transport δ t ht i g x) := by
  apply factor_ext (((moves δ t ht i g) _).mp (single_mem _ _)) (single_mem _ _)
  exact (single_apply _ _).symm

include ht in
theorem target_inner (g : H) (y : Fin a → T) (he : δ g = MulAut.conj y) (i : Fin a) :
    target δ t i g = i := by
  have hm := moves δ t ht i g
  rw [map_inv,he,← map_inv] at hm
  exact hm.unique (moves_factorPerm (MulAut.conj y⁻¹) i) |>.trans
    (DFunLike.congr_fun (factorPerm_conj y⁻¹) i)

theorem transport_inner (g : H) (y : Fin a → T) (he : δ g = MulAut.conj y) (i : Fin a) :
    transport δ t ht i g = MulAut.conj (y i)⁻¹ := by
  apply MulEquiv.ext
  intro z
  change δ g⁻¹ (single i z) (target δ t i g) = _
  rw [target_inner δ t ht g y he,map_inv,he,← map_inv,MulAut.conj_apply,
    MulAut.conj_apply,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,single_apply,Pi.inv_apply]
  rfl

end GI.Tables.Label.Factors
