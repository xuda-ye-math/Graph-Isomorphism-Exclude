module

public import GITheory.Auxiliary.SingleExponential.Projection.Reduced

@[expose] public section

/-!
# Two independent groups of labels

The two corrections are sent to opposite projection sides. Scalar
defects of projective multiplication disappear in the first correction.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite

variable {F G V A B : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]
    (P : Pair F G V A B) {H J : Subgroup G}
    (L : Lifts (P.D.action.comap H.subtype)) (R : Lifts (P.D.action.comap J.subtype))

abbrev first := L.side A (P.D.pull H.subtype).commutes

abbrev second := R.side B (P.other.pull J.subtype).commutes

theorem joint (h : ∀ (g : H) (z : J) (x : V),
    P.D.action.act g.val (P.D.action.act z.val x) =
      P.D.action.act z.val (P.D.action.act g.val x)) :
    Cross (first P L).operators (second P R).operators := by
  apply Side.joint
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact row_ext fun x => (P.cross a b x).symm
  · rintro g _ ⟨b,rfl⟩
    obtain ⟨c,hc⟩ := L.coherent g
    refine row_ext fun x => ?_
    change op b • push x (L.action g) = push (op b • x) (L.action g)
    rw [hc,hc,linear]
    exact congrArg ((c : F) • ·) (P.commutes (L.label g).val x b).symm
  · rintro z _ ⟨a,rfl⟩
    obtain ⟨c,hc⟩ := R.coherent z
    refine row_ext fun x => ?_
    change push (op a • x) (R.action z) = op a • push x (R.action z)
    rw [hc,hc,linear]
    exact congrArg ((c : F) • ·) (P.D.commutes (R.label z).val x a)
  · intro g z
    obtain ⟨c,hc⟩ := L.coherent g
    obtain ⟨d,hd⟩ := R.coherent z
    refine row_ext fun x => ?_
    change push (push x (L.action g)) (R.action z) = push (push x (R.action z)) (L.action g)
    rw [hd,hc,hc,hd,map_smul,map_smul,smul_comm]
    exact congrArg ((c : F) • ·) (congrArg ((d : F) • ·)
      (h (L.label g) (R.label z) x).symm)

theorem combined (g z : G) (a : Aˣ) (b : Bˣ) :
    ∃ c : Fˣ, ∀ x, P.move (g*z) a b x =
      op b.val • P.D.action.act z (op (scale c a).val • P.D.action.act g x) := by
  obtain ⟨c,hc⟩ := P.D.action.act_mul g z
  refine ⟨c,fun x => ?_⟩
  rw [Pair.move_apply,Context.move_apply,hc,P.D.commutes,scale_act,linear]

theorem solutions [Module.Finite F A] [Module.Finite F B] (x y : V) :
    (first P L).solutions (second P R) x y =
      (fun t : L.group × R.group => (L.label t.1).val * (R.label t.2).val) ⁻¹'
        P.solutions x y := by
  ext ⟨g,z⟩
  constructor
  · rintro ⟨u,v,hu⟩
    obtain ⟨a,ha⟩ := L.backward A (P.D.pull H.subtype).commutes g u
    obtain ⟨b,hb⟩ := R.backward B (P.other.pull J.subtype).commutes z v
    change push (push x ((first P L).matrix (g,u))) ((second P R).matrix (z,v)) = y at hu
    rw [hb,ha] at hu
    obtain ⟨c,hc⟩ := P.D.action.act_mul (L.label g).val (R.label z).val
    refine ⟨scale c⁻¹ a,b,?_⟩
    change P.move ((L.label g).val * (R.label z).val) (scale c⁻¹ a) b x = y
    rw [Pair.move_apply,Context.move_apply,hc,scale_act,linear a.val,← mul_smul,← Units.val_mul,
      inv_mul_cancel,Units.val_one,one_smul,← P.D.commutes]
    exact hu
  · rintro ⟨a,b,ha⟩
    obtain ⟨c,hc⟩ := combined P (L.label g).val (R.label z).val a b
    obtain ⟨u,hu⟩ := L.forward A (P.D.pull H.subtype).commutes g (scale c a)
    obtain ⟨v,hv⟩ := R.forward B (P.other.pull J.subtype).commutes z b
    refine ⟨u,v,?_⟩
    change push (push x ((first P L).matrix (g,u))) ((second P R).matrix (z,v)) = y
    rw [hv,hu]
    exact (hc x).symm.trans ha

end GI.Auxiliary.SingleExponential.Model
