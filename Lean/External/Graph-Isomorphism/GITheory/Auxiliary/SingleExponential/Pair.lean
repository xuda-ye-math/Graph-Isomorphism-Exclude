module

public import GITheory.Auxiliary.Tail
public import GITheory.Group.Cover

@[expose] public section

/-!
# A projective action with two commuting corrections

The units live in the two supplied algebras. Neither algebra has to act
faithfully. The first absorbs scalar defects of the projective lifts.
-/

namespace GI.Auxiliary.SingleExponential

open GI.Position.Batches GI.FiniteAlgebra MulOpposite

variable {F G H V A B : Type*} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
  [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
  [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]

structure Pair (F G V A B : Type*) [Field F] [Group G] [AddCommGroup V] [Module F V]
    [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V] where
  D : Context F G V A
  commutes : ∀ g x (b : B), D.action.act g (op b • x) = op b • D.action.act g x
  cross : ∀ (a : A) (b : B) (x : V), op a • op b • x = op b • op a • x

namespace Pair

variable (P : Pair F G V A B) (x y : V)

def other : Context F G V B := ⟨P.D.action,P.D.one,P.commutes⟩

def move (g : G) (a : Aˣ) (b : Bˣ) := (P.D.move g a).trans (P.other.move 1 b)

theorem move_apply (g : G) (a : Aˣ) (b : Bˣ) :
    P.move g a b x = op b.val • P.D.move g a x := P.other.move_one _ _

theorem move_commutes (g : G) (a : Aˣ) (b : B) :
    P.D.move g a (op b • x) = op b • P.D.move g a x := by
  rw [Context.move_apply,Context.move_apply,P.commutes,P.cross]

theorem move_mul (g h : G) (a u : Aˣ) (b v : Bˣ) :
    ∃ c : Aˣ, (P.move g a b).trans (P.move h u v) = P.move (g*h) c (b*v) := by
  obtain ⟨c,hc⟩ := P.D.move_mul g h a u
  refine ⟨c,LinearEquiv.ext fun w => ?_⟩
  rw [LinearEquiv.trans_apply,move_apply,move_apply,move_commutes,move_apply,← hc,
    LinearEquiv.trans_apply,Units.val_mul,op_mul,mul_smul]

theorem move_inv (g : G) (a : Aˣ) (b : Bˣ) :
    ∃ u : Aˣ, (P.move g a b).symm = P.move g⁻¹ u b⁻¹ := by
  obtain ⟨u,hu⟩ := P.D.move_inv g a
  refine ⟨u,LinearEquiv.ext fun w => ?_⟩
  obtain ⟨t,rfl⟩ := (P.move g a b).surjective w
  rw [LinearEquiv.symm_apply_apply,move_apply,move_apply,move_commutes,← hu,
    LinearEquiv.symm_apply_apply,← mul_smul,← op_mul,Units.mul_inv,op_one,one_smul]

theorem move_basic (g : G) : P.move g 1 1 = P.D.action.act g := by
  exact LinearEquiv.ext fun w => by
    rw [move_apply,Units.val_one,op_one,one_smul,P.D.move_basic]

def solutions : Set G := {g | ∃ (a : Aˣ) (b : Bˣ), P.move g a b x = y}

theorem compose {g h : G} {x y z : V} (hg : g ∈ P.solutions x y) (hh : h ∈ P.solutions y z) :
    g*h ∈ P.solutions x z := by
  obtain ⟨a,b,ha⟩ := hg
  obtain ⟨u,v,hu⟩ := hh
  obtain ⟨c,hc⟩ := P.move_mul g h a u b v
  exact ⟨c,b*v,by rw [← hc,LinearEquiv.trans_apply,ha,hu]⟩

theorem inverse {g : G} {x y : V} (h : g ∈ P.solutions x y) : g⁻¹ ∈ P.solutions y x := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨u,hu⟩ := P.move_inv g a b
  exact ⟨u,b⁻¹,by rw [← hu,LinearEquiv.symm_apply_apply]⟩

theorem ternary : TernaryClosed (P.solutions x y) := fun _ _ _ hg hh hk =>
  P.compose (P.compose hg (P.inverse hh)) hk

def stabilizer : Subgroup G where
  carrier := P.solutions x x
  one_mem' := ⟨1,1,by rw [move_basic,P.D.one]⟩
  mul_mem' := P.compose
  inv_mem' := P.inverse

theorem full_iff (l : List G) (hl : listGroup l = ⊤) :
    P.solutions x y = Set.univ ↔
      1 ∈ P.solutions x y ∧ ∀ g ∈ l, g ∈ P.solutions x x := by
  constructor
  · intro h
    have all (g : G) : g ∈ P.solutions x y := h.symm ▸ Set.mem_univ g
    exact ⟨all 1,fun g _ => by simpa using P.compose (all g) (P.inverse (all 1))⟩
  · rintro ⟨hone,hgen⟩
    have le : listGroup l ≤ P.stabilizer x := (Subgroup.closure_le _).mpr fun g => hgen g
    rw [hl] at le
    refine Set.eq_univ_of_forall fun g => ?_
    have hg : g ∈ P.solutions x x := le (Subgroup.mem_top g)
    simpa using P.compose hg hone

theorem tail_iff (g z : G) :
    g*z ∈ P.solutions x y ↔ g ∈ P.solutions x ((P.D.action.act z).symm y) := by
  have hz : z ∈ P.solutions ((P.D.action.act z).symm y) y :=
    ⟨1,1,by rw [move_basic,LinearEquiv.apply_symm_apply]⟩
  exact ⟨fun h => by simpa using P.compose h (P.inverse hz),fun h => P.compose h hz⟩

def pull (f : H →* G) : Pair F H V A B where
  D := P.D.pull f
  commutes h := P.commutes (f h)
  cross := P.cross

theorem translated (K : Subgroup G) (z : G) :
    (P.pull K.subtype).solutions x ((P.D.action.act z).symm y) =
      {k : K | k.val*z ∈ P.solutions x y} :=
  Set.ext fun k => (P.tail_iff x y k.val z).symm

end Pair

end GI.Auxiliary.SingleExponential
