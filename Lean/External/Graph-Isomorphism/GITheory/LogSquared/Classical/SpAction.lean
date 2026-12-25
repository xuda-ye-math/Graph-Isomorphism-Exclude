module

public import GITheory.LogSquared.Classical.SpSpace
public import GITheory.Group.Classification.Bridge.Classical.Linear

@[expose] public section

/-!
# Recognizing the full isometry group of the alternating form
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

def asLinear : GL (Fin n ⊕ Fin n) F ≃* (Col n F ≃ₗ[F] Col n F) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv F _)

theorem mem_iff (g : GL (Fin n ⊕ Fin n) F) :
    g ∈ StatedSp n F ↔ ∀ x y, bracket (asLinear g x) (asLinear g y) = bracket x y := by
  have iff' (a : GL (Fin n ⊕ Fin n) F) :
      a.valᵀ * fromBlocks 0 1 (-1) 0 * a.val = fromBlocks 0 1 (-1) 0 ↔
      ∀ x y, bracket (asLinear a x) (asLinear a y) = bracket x y := by
    rw [← GI.Simple.ClassicalBridge.symplectic_iff, GI.Symplectic.preserves_iff]
    simp only [bracket_matrix,neg_inj]
    rfl
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem a h => exact (iff' a).mp h
    | one => intro x y; rw [map_one]; rfl
    | mul a b _ _ ha hb =>
      intro x y
      rw [map_mul,mul_apply_eq_comp,mul_apply_eq_comp,ha,hb]
    | inv a _ ha =>
      intro x y
      rw [map_inv]
      simpa using (ha ((asLinear a).symm x) ((asLinear a).symm y)).symm
  exact fun h => Subgroup.subset_closure ((iff' g).mpr h)

def act (g : StatedSp n F) := asLinear g.val
def shift (g : StatedSp n F) := (act g).toAddEquiv

theorem invariant (g : StatedSp n F) (x y : Col n F) :
    bracket (act g x) (act g y) = bracket x y := (mem_iff g.val).mp g.property x y

theorem ext {g h : StatedSp n F} (he : ∀ x, act g x = act h x) : g = h :=
  Subtype.ext (asLinear.injective (LinearEquiv.ext he))

def realize (e : Col n F ≃ₗ[F] Col n F) (h : ∀ x y, bracket (e x) (e y) = bracket x y) :
    StatedSp n F :=
  ⟨asLinear.symm e,(mem_iff _).mpr (by rw [MulEquiv.apply_symm_apply]; exact h)⟩

theorem act_realize (e : Col n F ≃ₗ[F] Col n F)
    (h : ∀ x y, bracket (e x) (e y) = bracket x y) : act (realize e h) = e :=
  MulEquiv.apply_symm_apply _ _

theorem act_mul (g h : StatedSp n F) (x : Col n F) :
    act (g*h) x = act g (act h x) := by
  simp [act]

theorem act_one (x : Col n F) : act (1 : StatedSp n F) x = x := by simp [act]

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
