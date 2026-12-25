module

public import GIReduce.LogSquared.Positions.TreeDualDetectSite
public import GIReduce.LogSquared.Positions.TreeDualCentralLift

@[expose] public section

/-! # Testing the kernel of a named coordinate by intrinsic commutation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

variable [Finite G] {p r : ℕ} (k : High G p r) (i : k.I)

def factor := (Pi.evalMonoidHom k.T i).comp k.projection

theorem agree (y : (cover k i).L) : factor k i y.val = (cover k i).proj y := by
  change k.projection y.val i = _
  rw [(cover k i).agrees y]
  exact Pi.mulSingle_eq_same _ _

theorem surjective : Surjective (factor k i) := by
  intro y
  obtain ⟨z,rfl⟩ := (cover k i).onto y
  exact ⟨z.val,agree k i z⟩

theorem kernel (x : k.E) :
    factor k i x = 1 ↔ ∀ y : (cover k i).L, x*y.val = y.val*x := by
  constructor
  · intro h y
    let B := (cover k i).L.map k.projection
    have _ : Group.IsPerfect B := Group.IsPerfect.map _
    apply lift_centralizes k.projection k.onto k.central B x _
      y.val (Subgroup.mem_map_of_mem _ y.property)
    rintro ⟨a,b,hb,rfl⟩
    change k.projection x * k.projection b * (k.projection x)⁻¹ = k.projection b
    rw [(cover k i).agrees ⟨b,hb⟩,mul_inv_eq_iff_eq_mul]
    funext j
    change k.projection x j * Pi.mulSingle i _ j = Pi.mulSingle i _ j * k.projection x j
    by_cases e : j = i
    · subst j
      change k.projection x i = 1 at h
      rw [h,one_mul,mul_one]
    rw [Pi.mulSingle_eq_of_ne e,mul_one,one_mul]
  · intro h
    apply mem_bot.mp
    rw [← Simple.center_bot (T := k.T i)]
    apply mem_center_iff.mpr
    intro z
    obtain ⟨y,rfl⟩ := (cover k i).onto z
    rw [← agree,← map_mul,← map_mul,h]

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
