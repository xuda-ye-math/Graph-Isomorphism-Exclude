module

public import GITheory.LogSquared.Classical.SuPair
public import GITheory.Group.Classification.Bridge.Classical.Unitary

@[expose] public section

/-!
# Realizing determinant-one isometries in the unitary catalogue
-/

namespace GI.LogSquared.Classical.Twist.Data.Unitary
open CFSG.Open GI.Height.OuterBudget.Unitary Multiplicative
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] [StarRing F] {n q : ℕ}

open Matrix

structure Model (F : Type) [Field F] [StarRing F] (q : ℕ) where
  power : ∀ x : F, star x = x^q
  z : F
  moved : star z ≠ z
  k : F
  trace : k + star k = 1

def asLinear : GL (Fin n) F ≃* (Col n F ≃ₗ[F] Col n F) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv F _)

def act (g : StatedSU n q F) := asLinear g.val
def action (g : StatedSU n q F) := (act g).toAddEquiv

variable (d : Model F q)

include d in
theorem mem_iff (g : GL (Fin n) F) :
    g ∈ StatedSU n q F ↔ LinearEquiv.det (asLinear g) = 1 ∧
      ∀ x y, B (asLinear g x) (asLinear g y) = B x y := by
  have iff' (a : GL (Fin n) F) :
      a.val.det = 1 ∧ (a.val.map (· ^ q))ᵀ * a.val = 1 ↔
        LinearEquiv.det (asLinear a) = 1 ∧ ∀ x y, B (asLinear a x) (asLinear a y) = B x y := by
    apply and_congr
    · rw [← Units.val_inj,LinearEquiv.coe_det]
      change a.val.det = 1 ↔ LinearMap.det (Matrix.toLin' a.val) = 1
      rw [LinearMap.det_toLin']
    have h : a.val.map (· ^ q) = a.val.map star := by ext; simp [d.power]
    rw [h]
    change star a.val * a.val = 1 ↔ _
    rw [← mem_unitaryGroup_iff',GI.Hermitian.unitary_iff]
    rfl
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem a h => exact (iff' a).mp h
    | one => rw [map_one,map_one]; exact ⟨rfl,fun _ _ => rfl⟩
    | mul a b _ _ ha hb =>
      rw [map_mul,map_mul,ha.1,hb.1,one_mul]
      exact ⟨rfl,fun x y => (ha.2 _ _).trans (hb.2 x y)⟩
    | inv a _ ha =>
      rw [map_inv,map_inv,ha.1,inv_one]
      refine ⟨rfl,fun x y => ?_⟩
      simpa using (ha.2 ((asLinear a).symm x) ((asLinear a).symm y)).symm
  exact fun h => Subgroup.subset_closure ((iff' g).mpr h)

include d in
theorem invariant (g : StatedSU n q F) (x y : Col n F) :
    B (act g x) (act g y) = B x y := ((mem_iff d g.val).mp g.property).2 x y

include d in
theorem det_act (g : StatedSU n q F) :
    LinearEquiv.det (act g) = 1 := ((mem_iff d g.val).mp g.property).1

omit [StarRing F] in
theorem ext {g h : StatedSU n q F} (he : ∀ x, act g x = act h x) : g = h :=
  Subtype.ext (asLinear.injective (LinearEquiv.ext he))

def realize (e : Col n F ≃ₗ[F] Col n F) (hd : LinearEquiv.det e = 1)
    (h : ∀ x y, B (e x) (e y) = B x y) : StatedSU n q F :=
  ⟨asLinear.symm e,(mem_iff d _).mpr (by rw [MulEquiv.apply_symm_apply]; exact ⟨hd,h⟩)⟩

theorem act_realize (e : Col n F ≃ₗ[F] Col n F) (hd : LinearEquiv.det e = 1)
    (h : ∀ x y, B (e x) (e y) = B x y) : act (realize d e hd h) = e :=
  MulEquiv.apply_symm_apply _ _

omit [StarRing F] in
theorem act_mul (g h : StatedSU n q F) (x : Col n F) :
    act (g*h) x = act g (act h x) := by simp [act]

omit [StarRing F] in
theorem act_one (x : Col n F) : act (1 : StatedSU n q F) x = x := by simp [act]

end
end GI.LogSquared.Classical.Twist.Data.Unitary
