module

public import GIReduce.LogSquared.Coordinates.SlotEquality
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Extension

@[expose] public section

/-! # Descent with an exact value at every lift of the requested image -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.FiniteAlgebra Module GI.Vector.Coordinates
namespace SlotFrame
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [DecidableEq P] [Nontrivial N.V]

variable {G : Type} [Group G] (π : C.slotFix i →* G) (hk : π.ker ≤ (C.movingAut i).ker)

def value (x : π.range) := action C i (Function.surjInv π.rangeRestrict_surjective x)

include hk in
theorem value_at (g : C.slotFix i) :
    value C i π (π.rangeRestrict g) = action C i g := by
  apply action_eq
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul]
  apply hk
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
  exact congrArg Subtype.val
    (Function.rightInverse_surjInv π.rangeRestrict_surjective (π.rangeRestrict g))

def measuredImage : ProjectiveRight N.powerBase.K π.range (C.movingSpace i) where
  act := value C i π
  act_mul x y := by
    obtain ⟨g,rfl⟩ := π.rangeRestrict_surjective x
    obtain ⟨k,rfl⟩ := π.rangeRestrict_surjective y
    rw [← map_mul, value_at C i π hk, value_at C i π hk, value_at C i π hk]
    obtain ⟨a,ha⟩ := proportional C i g
    obtain ⟨b,hb⟩ := proportional C i k
    obtain ⟨c,hc⟩ := proportional C i (g*k)
    obtain ⟨u,hu⟩ := (C.fixedAction i).act_mul g k
    refine ⟨(c*u)*(b*a)⁻¹,fun v => ?_⟩
    change lift C i (g*k) v = _ • lift C i k (lift C i g v)
    refine (hc v).trans ((congrArg ((c : N.powerBase.K) • ·) (hu v)).trans ?_)
    rw [hb,ha,map_smul,← mul_smul,← mul_smul,← Units.val_mul,
      ← Units.val_mul,← mul_smul,← Units.val_mul,mul_assoc _ b a,inv_mul_cancel_right]

theorem image_at (g : C.slotFix i) :
    (measuredImage C i π hk).act (π.rangeRestrict g) = action C i g :=
  value_at C i π hk g

theorem measured_factor (g : C.slotFix i) :
    ∃ c : N.powerBase.Kˣ, ∀ v, (measuredImage C i π hk).act (π.rangeRestrict g) v =
      (c : N.powerBase.K) • (C.fixedAction i).act g v := by
  rw [image_at]
  exact proportional C i g

end SlotFrame

end GI.LogSquared.Coordinates.Native
end
