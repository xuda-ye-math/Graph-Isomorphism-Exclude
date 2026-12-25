module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Conjugate
public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Axis

@[expose] public section

/-!
# The middle layer of a Sylow subgroup fixing the first axis

Project the perpendicular hyperplane modulo its axis onto the
complementary vector space. The p-group action on that space fixes
a nonzero vector since the characteristic divides its cardinality.
-/

namespace GI.Height.OuterBudget.Quad.Levi

open GI.Orthogonal

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z}

def layer (g : Omega R) : Z →ₗ[F] Z where
  toFun z := (g.val ((0,0),z)).2
  map_add' x y := by
    rw [show ((0,0),x+y) = (((0,0),x) : Model F Z) + ((0,0),y) by simp, map_add]
    rfl
  map_smul' a x := by
    rw [show ((0,0),a • x) = a • (((0,0),x) : Model F Z) by simp, map_smul]
    rfl

theorem layer_apply (g : Omega R) (z : Z) : layer g z = (g.val ((0,0),z)).2 := rfl

theorem layer_eq {g : Omega R} (hg : g.val (left F Z) = left F Z)
    {x : Model F Z} (hx : x.1.2 = 0) : (g.val x).2 = layer g x.2 := by
  have he : x = x.1.1 • left F Z + ((0,0),x.2) := by
    simp [left, Prod.ext_iff, hx]
  conv_lhs => rw [he]
  rw [map_add, map_smul, hg]
  simp [layer_apply, left]

theorem layer_mul {g h : Omega R} (hg : g.val (left F Z) = left F Z)
    (hh : h.val (left F Z) = left F Z) (x : Z) :
    layer (g*h) x = layer g (layer h x) := by
  rw [layer_apply, mul_apply, layer_eq hg (Recognize.second hh ((0,0),x))]
  rfl

variable [Finite F] [Finite Z] (hr : Regular R)
    (S : Sylow (ringChar F) (Omega R))
    (hs : ∀ g ∈ S.toSubgroup, g.val (left F Z) = left F Z)

include hr hs in
theorem layer_fixed : ∃ x : Z, x ≠ 0 ∧ ∀ g ∈ S.toSubgroup, layer g x = x := by
  let _ := Fintype.ofFinite F
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have hc : ringChar F ∣ Nat.card Z := by
    have hf : ringChar F ∣ Nat.card F := by
      rw [Nat.card_eq_fintype_card]
      exact (CharP.cast_eq_zero_iff F _ _).mp (Nat.cast_card_eq_zero F)
    rw [Module.natCard_eq_pow_finrank (K := F)]
    exact hf.trans (dvd_pow_self _ (Nat.ne_of_gt hr.nontrivial))
  let _ : Finite (Omega R) := Finite.of_injective (fun g : Omega R => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let _ : MulAction S.toSubgroup Z := {
    smul := fun g x => layer g.val x
    one_smul := fun _ => rfl
    mul_smul := fun g h x => layer_mul (hs _ g.property) (hs _ h.property) x }
  have h₀ : (0 : Z) ∈ MulAction.fixedPoints S.toSubgroup Z := fun g => map_zero (layer g.val)
  obtain ⟨x,hx,he⟩ := S.isPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    Z hc h₀
  exact ⟨x,he.symm,fun g hg => hx ⟨g,hg⟩⟩

end GI.Height.OuterBudget.Quad.Levi
