module

public import GITheory.Table.Label.Coordinates

@[expose] public section

/-!
# Local images embed in the automorphism group

The coordinate map of a stabilizer element is a genuine automorphism.
Its inverse comes from the inverse acting element. This gives an
alternative to the generator-list estimate for local orders.
-/

namespace GI.Tables.Label.Factors

open GI.Tables.Label.Columns

variable {H T : Type} [Group H] [Group T] {a b : ℕ}
    [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T]
    (δ : H →* MulAut (Fin a → T)) (t : T) (ht : t ≠ 1)

def localAut (i : Fin a) (g : (parents δ t ht).stabilizer i) : MulAut T where
  toFun := entry δ t i g.val
  invFun := entry δ t i g.val⁻¹
  left_inv x := by
    have he := entry_mul δ t ht i g.val g.val⁻¹ x
    rw [mul_inv_cancel,entry_one δ t ht,show target δ t i g.val = i from g.property] at he
    exact he.symm
  right_inv x := by
    have he := entry_mul δ t ht i g.val⁻¹ g.val x
    rw [inv_mul_cancel,entry_one δ t ht,show target δ t i g.val⁻¹ = i from g⁻¹.property] at he
    exact he.symm
  map_mul' := map_mul _

theorem aut_order (e : T ≃ Fin b) (i : Fin a) :
    Nat.card ((layer δ t ht e).children i).action.toPerm.range ≤ Nat.card (MulAut T) := by
  let : Finite T := Finite.of_injective e e.injective
  apply (layer δ t ht e).order_by i (localAut δ t ht i)
  intro g h he y hy
  obtain ⟨j,x,rfl⟩ := exists_tag y
  obtain ⟨x,rfl⟩ := e.surjective x
  change column (tag j (e x)) = i at hy
  rw [column_tag] at hy
  subst j
  have hh : entry δ t i g.val x = entry δ t i h.val x := DFunLike.congr_fun he x
  change move δ t e g.val (tag i (e x)) = move δ t e h.val (tag i (e x))
  rw [move_tag,move_tag,hh,show target δ t i g.val = i from g.property,
    show target δ t i h.val = i from h.property]

end GI.Tables.Label.Factors
