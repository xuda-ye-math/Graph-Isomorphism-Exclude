module

public import GITheory.Position.Batches.OrbitSpan
public import GITheory.Position.Batches.Section

@[expose] public section

/-!
# Operators commuting with the complement on a cyclic space

The restricted commutation identity is stated for ambient pairs of
vectors in U. This avoids choosing restricted matrices. Two commuting
operators agreeing on a cyclic generator agree on the whole space.
Every test algebra consists of commuting operators.
-/

namespace GI.Position.Batches.Context

open Module MulOpposite

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) (Y : Subgroup H) (U : Submodule F V)

def central : Subalgebra F (RowEnd F U) where
  carrier := {a | ∀ g ∈ Y, ∀ x y : U, D.action.act g x.val = y.val →
    D.action.act g (a.unop x).val = (a.unop y).val}
  zero_mem' g _ _ _ _ := map_zero (D.action.act g)
  add_mem' {a b} ha hb g hg x y h := by
    change D.action.act g ((a.unop x).val + (b.unop x).val) =
      (a.unop y).val + (b.unop y).val
    rw [map_add,ha g hg x y h,hb g hg x y h]
  one_mem' _ _ _ _ h := h
  mul_mem' {a b} ha hb g hg x y h := hb g hg _ _ (ha g hg x y h)
  algebraMap_mem' a g _ x y h := by
    rw [Algebra.algebraMap_eq_smul_one]
    change D.action.act g (a • x.val) = a • y.val
    rw [map_smul,h]

theorem central_ext (x : U) (hu : U = D.orbitSpan Y x.val)
    {a b : RowEnd F U} (ha : a ∈ D.central Y U) (hb : b ∈ D.central Y U)
    (he : a.unop x = b.unop x) : a = b := by
  let P := (a.unop-b.unop).ker
  have hsub : U ≤ P.map U.subtype := by
    conv_lhs => rw [hu]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    have hm : D.action.act g x.val ∈ U := hu.ge (D.mem_orbitSpan Y x.val hg)
    let y : U := ⟨_,hm⟩
    refine Submodule.mem_map.mpr ⟨y,LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_),rfl⟩
    apply Subtype.ext
    rw [← ha g hg x y rfl,← hb g hg x y rfl,he]
  apply row_ext
  intro y
  obtain ⟨z,hz,hzy⟩ := Submodule.mem_map.mp (hsub y.property)
  have hy : z = y := Subtype.ext hzy
  subst z
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hz)

theorem induced_central : induced C U ≤ D.central Y U := by
  intro a ha
  obtain ⟨c,hc⟩ := (induced_iff C U a).mp ha
  intro g _ x y he
  rw [hc,hc,D.commutes,he]

def Commutes (M : Subgroup H) : Prop :=
  ∀ g ∈ M, ∀ y ∈ Y, ∀ x, D.action.act g (D.action.act y x) =
    D.action.act y (D.action.act g x)

variable {M : Subgroup H} (h : D.Commutes Y M)

include h in
theorem restricted_central {g : H} (hg : g ∈ M) {u : Cˣ}
    (hu : U.map (D.move g u).toLinearMap = U) :
    (restrictTo hu).val ∈ D.central Y U := by
  intro y hy x z he
  rw [restrict_apply,restrict_apply,move_apply,move_apply,D.commutes,
    ← h g hg y hy x.val,he]

namespace Corrections

variable {D U}

theorem test_central (E : D.Corrections M U) (L : Subgroup (D.batchGroup M U))
    (h : D.Commutes Y M) : E.testAlgebra L ≤ D.central Y U := by
  change (E.testAlgebra L).toSubmodule ≤ (D.central Y U).toSubmodule
  rw [E.testAlgebra_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,_,a,ha,rfl⟩
  exact (D.central Y U).mul_mem
    (D.restricted_central Y U h g.property.1 (E.carries g)) (D.induced_central Y U ha)

end Corrections

end GI.Position.Batches.Context
