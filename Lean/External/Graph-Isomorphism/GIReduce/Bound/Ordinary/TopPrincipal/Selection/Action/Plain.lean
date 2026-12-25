module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Projection
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Motion

@[expose] public section

/-!
# Slots retained without a letter quotient

The projective action of the automorphism image induces a normalized
action on the entire fourth tensor. The comparison is valid on all
vectors of that tensor, including sums of decomposable vectors.
-/

namespace GI.Vector.Coordinates.Normalized

open GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F H V : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]

theorem fourth_scale (a b : V ≃ₗ[F] V) (c : Fˣ)
    (hc : ∀ v, a v = (c : F) • b v) (w : FourthPower.Space F V) :
    fourth F a w = ((c ^ 4 : Fˣ) : F) • fourth F b w := by
  have h (x : V ⊗[F] V) :
      TensorProduct.congr a a x = ((c ^ 2 : Fˣ) : F) • TensorProduct.congr b b x :=
    double_compare (V := fun _ : Unit => V) (i := ()) rfl a b c
      (fun f => hc (f ())) (fun _ => x)
  rw [show c ^ 4 = (c ^ 2) ^ 2 from pow_mul c 2 2]
  exact double_compare (V := fun _ : Unit => V ⊗[F] V) (i := ()) rfl
    (TensorProduct.congr a a) (TensorProduct.congr b b) (c ^ 2)
    (fun f => h (f ())) (fun _ => w)

noncomputable def onFourth (T : Normalized F H V) :
    Normalized F H (FourthPower.Space F V) where
  act g := fourth F (T.act g)
  one w := by
    have h : T.act 1 = LinearEquiv.refl F V := LinearEquiv.ext T.one
    simp [h, fourth]
  act_mul g h := by
    obtain ⟨c,hc⟩ := T.act_mul g h
    refine ⟨c^4,fun w => ?_⟩
    have he := fourth_scale (T.act (g*h)) ((T.act g).trans (T.act h)) c hc w
    simp only [fourth, TensorProduct.congr_trans, LinearEquiv.trans_apply] at he
    exact he

end GI.Vector.Coordinates.Normalized

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.Vector.Coordinates

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    {z : Selection B} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E) (i : z.family.I) [DecidableEq (z.localAut i).range]
    (l : (z.localAut i).range → z.slotStabilizer i)
    (hl : Function.RightInverse l (z.localAut i).rangeRestrict)

noncomputable def plain : Normalized E (z.localAut i).range (FourthPower.Space E (S.V i)) :=
  (Normalized.ofProjective (S.imageAction i (z.localAut i) le_rfl l hl)).onFourth

theorem plain_factor (g : z.slotStabilizer i) :
    ∃ c : Eˣ, ∀ v, (S.plain i l hl).act ((z.localAut i).rangeRestrict g) v =
      (c : E) • fourth E (S.fixedLift i g) v := by
  obtain ⟨c,hc⟩ := Normalized.quotient_factor (S.fixedAction i)
    (z.localAut i).rangeRestrict l hl (S.image_kernel i (z.localAut i) le_rfl) g
  exact ⟨c ^ 4, Normalized.fourth_scale _ _ c hc⟩

end GI.Vector.Affine.Frame.Selection.Presentation
