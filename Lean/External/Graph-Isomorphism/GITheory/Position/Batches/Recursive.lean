module

public import GITheory.Position.Batches.CosetTest

@[expose] public section

/-!
# The recursive mixed transport instance

The full complement acts on the cyclic span. Restriction preserves
projective products, the normalized identity and all specified commuting
pairs. Test units act by their row endomorphisms. Commutation with all
complement lifts puts their action after the chosen complement element.
-/

namespace GI.Position.Batches

open Module MulOpposite GI.FiniteAlgebra

section Rows

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (R : Subalgebra F (RowEnd F V))

def rowHom : Rᵐᵒᵖ →ₐ[F] End F V :=
  (AlgEquiv.opOp F (End F V)).symm.toAlgHom.comp (AlgHom.op R.val)

scoped instance rowModule : Module Rᵐᵒᵖ V := Module.compHom V (rowHom R).toRingHom

scoped instance rowTower : IsScalarTower F Rᵐᵒᵖ V :=
  ⟨fun _ _ _ => rfl⟩

theorem row_smul (a : R) (x : V) : op a • x = a.val.unop x := rfl

end Rows

namespace Context

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) {U : Submodule F V} {Y : Subgroup H} {x : U}
  (hu : U = D.orbitSpan Y x.val)

include hu in
theorem invariant (v : Y) : U.map (D.action.act v.val).toLinearMap = U := by
  exact (congrArg (Submodule.map (D.action.act v.val).toLinearMap) hu).trans
    ((D.orbitSpan_preserved Y x.val v.val v.property).trans hu.symm)

def restriction : ProjectiveRight F Y U where
  act v := (D.action.act v.val).ofSubmodules U U (D.invariant hu v)
  act_mul g h := by
    obtain ⟨a,ha⟩ := D.action.act_mul g.val h.val
    refine ⟨a,fun z => Subtype.ext ?_⟩
    simp only [LinearEquiv.ofSubmodules_apply,Submodule.coe_smul_of_tower,Subgroup.coe_mul,ha]

theorem restriction_apply (v : Y) (z : U) :
    ((D.restriction hu).act v z).val = D.action.act v.val z.val :=
  LinearEquiv.ofSubmodules_apply _ _ _

theorem restriction_commutes {g h : Y}
    (hgh : ∀ z : V, D.action.act g.val (D.action.act h.val z) =
      D.action.act h.val (D.action.act g.val z)) (z : U) :
    (D.restriction hu).act g ((D.restriction hu).act h z) =
      (D.restriction hu).act h ((D.restriction hu).act g z) := by
  apply Subtype.ext
  simp only [restriction_apply,hgh]

namespace Corrections

variable {D} {M : Subgroup H} (E : D.Corrections M U) (hc : D.Commutes Y M)
    (L : Subgroup (D.batchGroup M U))

def child : Context F Y U (E.testAlgebra L) where
  action := D.restriction hu
  one z := Subtype.ext (by rw [restriction_apply,Subgroup.coe_one,D.one])
  commutes g z c := by
    apply Subtype.ext
    rw [row_smul,row_smul,restriction_apply]
    exact E.test_central Y L hc c.property g.val g.property _ _ (D.restriction_apply hu g z).symm

theorem passes_iff (y : U) (g : D.batchGroup M U) (v : Y) :
    E.passes x y g v.val (E.testAlgebra L) ↔
    ∃ a, (E.child hu hc L).move v a ((E.lift g).val.unop x) = y := by
  apply exists_congr
  intro a
  rw [row_mul,← Subtype.val_inj,move_apply,← (E.child hu hc L).commutes]
  rw [← D.restriction_apply hu v]
  rfl

end Corrections
end Context
end GI.Position.Batches
