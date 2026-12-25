module

public import GITheory.Auxiliary.SingleExponential.Operators.Images
public import GITheory.Auxiliary.Projection.Action

@[expose] public section

/-!
# Exact smaller requests for omitted-label tests

The retained linear group acts on the original vector space. The
omitted group and the opposite coefficient algebra contribute one
correcting algebra. The other correcting algebra is the image of
the original right action. The field can be the native field or
any smaller field over which coordinates are supplied.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection GI.Auxiliary.Common

namespace Anchor

variable (k : Type*) [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
variable [Algebra k C] [IsScalarTower k K C]
variable {H J : Subgroup G} (h : H ≤ B.σ.ker) (j : J ≤ B.σ.ker)
    (comm : ∀ a ∈ J, ∀ b ∈ H, a*b = b*a)

def side : Side k J V where
  coeff := (actionOver k P.post).range
  action := (P.ρ.over k j).toHomUnits
  commute a _ hb := by
    obtain ⟨b,rfl⟩ := hb
    exact congrArg (rowOver k) (P.rows_post j a b).symm

def request (comm : ∀ a ∈ J, ∀ b ∈ H, a*b = b*a) :
    Pair k J V (actionOver k P.post).range (algebraOver k (P.omitted h)) where
  D := (P.side k j).context
  commutes a x b := by
    rcases b with ⟨_,c,hc,rfl⟩
    exact congrArg (fun f : RowEnd K V => f.unop x)
      (P.rows_omitted h j (a := a) (comm a a.property) _ hc).symm
  cross a b x := by
    rcases a with ⟨_,r,rfl⟩
    rcases b with ⟨_,c,hc,rfl⟩
    exact congrArg (fun f : RowEnd K V => f.unop x) (P.post_omitted h r _ hc).symm

theorem request_act (a : J) (x : V) :
    (P.request k h j comm).D.action.act a x = P.ρ.act a x := rfl

theorem request_move (a : J) {x : V} (hx : P.read x = 1) (s : Cˣ)
    (b : (algebraOver k (P.omitted h))ˣ) :
    (P.request k h j comm).move a ((P.down k j).postUnits (x := x) hx s) b x =
      push (P.byRight a s x) (extend b) := by
  refine ((P.request k h j comm).move_apply x a _ b).trans ?_
  rw [byRight,P.act_right,B.entrywise _ (j (J.inv_mem a.property))]
  rfl

variable [H.Normal] [Finite C] [Module.Finite k V]

theorem request_iff (a : J) {x : V} (hx : P.read x = 1) (y : V) :
    a ∈ (P.request k h j comm).solutions x y ↔ a.val ∈ (P.first h).solutions x y := by
  have units (s : Cˣ) := ((P.probe h).test_down k j x y a s).symm.trans
    (((P.probe h).down k j).units x y a s)
  constructor
  · rintro ⟨u,b,e⟩
    obtain ⟨s,rfl⟩ := ((P.down k j).postUnits (x := x) hx).surjective u
    rw [P.request_move] at e
    exact ⟨s,(units s).mpr ⟨b,e⟩⟩
  rintro ⟨s,hs⟩
  obtain ⟨b,hb⟩ := (units s).mp hs
  exact ⟨_,b,(P.request_move k h j comm a hx s b).trans hb⟩

theorem reduce {x : V} (hx : P.read x = 1) (y : V) (a : J) (b : H) (r : G) :
    b.val * a.val * r ∈ (P.first h).solutions x y ↔
    a ∈ (P.request k h j comm).solutions x (P.ρ.act r⁻¹ y) := by
  rw [P.request_iff k h j comm a hx]
  change (∃ s, (P.first h).test x y _ s) ↔ _
  simp_rw [(P.first h).tail x y (b.val*a.val) r]
  exact (P.first h).drop _ (P.dropped h x b)

theorem reduce_flip {x : V} (hx : P.read x = 1) (y : V) (a : J) (b : H) (r : G) :
    b.val * a.val * r ∈ (P.second h).solutions x y ↔
    a ∈ (P.flip.request k h j comm).solutions x (P.ρ.act r⁻¹ y) := by
  let _ : Finite Cᵐᵒᵖ := Finite.of_injective unop unop_injective
  rw [second,Question.reverse_iff]
  exact P.flip.reduce k h j comm (congrArg op hx) y a b r

end Anchor
end GI.Auxiliary.SingleExponential.Operators
