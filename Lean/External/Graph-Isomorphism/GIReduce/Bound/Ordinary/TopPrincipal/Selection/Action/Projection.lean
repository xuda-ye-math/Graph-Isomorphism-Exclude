module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Fixed
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Alternating
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.LocalPerm

@[expose] public section

/-!
# The formal actions on local images

The full stabilizer acts through its actual image on automorphisms.
At a natural alternating slot the corresponding permutation image
contains the alternating group. Both actions come from the same
geometric lifts and give a scalar comparison for every stabilizer
element, including elements outside the simple subgroup.
-/

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.FiniteAlgebra GI.Vector.Coordinates Equiv

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    {z : Selection B} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E) (i : z.family.I)

section Image

variable {G : Type} [Group G] (π : z.slotStabilizer i →* G)
    (hk : π.ker ≤ (z.localAut i).ker) (l : π.range → z.slotStabilizer i)
    (hl : Function.RightInverse l π.rangeRestrict)

include hk in
theorem image_kernel :
    Normalized.ScalarKernel (S.fixedAction i) π.rangeRestrict :=
  fun g hg => S.fixed_kernel i g (hk (show g ∈ π.ker from congrArg Subtype.val hg))

def imageAction : ProjectiveRight E π.range (S.V i) where
  act x := S.fixedLift i (l x)
  act_mul := (Normalized.descend (S.fixedAction i) π.rangeRestrict l hl
    (S.image_kernel i π hk)).act_mul

theorem image_factor (g : z.slotStabilizer i) :
    ∃ c : Eˣ, ∀ v, (S.imageAction i π hk l hl).act (π.rangeRestrict g) v =
      (c : E) • S.fixedLift i g v :=
  Normalized.proportional (S.fixedAction i) π.rangeRestrict (S.image_kernel i π hk)
    (hl (π.rangeRestrict g))

theorem image_stationary (g : z.slotStabilizer i) :
    ∃ c : Eˣ, ∀ v : ∀ k, S.V k, S.motion.move g.val v i =
      (c : E) • (S.imageAction i π hk l hl).act (π.rangeRestrict g) (v i) := by
  obtain ⟨c, hc⟩ := S.image_factor i π hk l hl g
  refine ⟨c⁻¹, fun v => ?_⟩
  rw [hc, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul, S.fixedLift_apply]

end Image

section Letters

variable (A : S.Actions) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (e : z.family.T i ≃* alternatingGroup Ω) (h7 : 7 ≤ Nat.card Ω)
    (l : (z.localPerm i e h7).range → z.slotStabilizer i)
    (hl : Function.RightInverse l (z.localPerm i e h7).rangeRestrict)

theorem letter_kernel :
    (z.localPerm i e h7).ker ≤ (z.localAut i).ker :=
  fun g hg => (z.localPerm_eq_one i e h7 g).mp hg

def extension : (S.alternatingSlot A i e h7).Extension (z.localPerm i e h7).range where
  full := z.alternating_le_localPerm i e h7
  τ := show ProjectiveRight E (z.localPerm i e h7).range (S.V i) from {
    act x := S.fixedLift i (l x)
    act_mul := (S.imageAction i (z.localPerm i e h7) (letter_kernel i e h7) l hl).act_mul
  }
  agrees x := by
    obtain ⟨u, rfl⟩ := (e.surjective.comp (z.family.slot i).onto) x
    let w := Subgroup.inclusion (z.le_slotStabilizer i) u
    have he : Subgroup.inclusion (z.alternating_le_localPerm i e h7)
        (e ((z.family.slot i).π u)) = (z.localPerm i e h7).rangeRestrict w :=
      Subtype.ext (z.localPerm_inner i e h7 u).symm
    obtain ⟨b, hb⟩ := S.image_factor i (z.localPerm i e h7) (letter_kernel i e h7) l hl w
    obtain ⟨c, hc⟩ := S.fixed_inner i A u
    obtain ⟨r, hr⟩ := (A i).agrees u
    refine ⟨(b*c)*r⁻¹, fun v => ?_⟩
    change (S.imageAction i (z.localPerm i e h7) (letter_kernel i e h7) l hl).act
      (Subgroup.inclusion (z.alternating_le_localPerm i e h7) (e ((z.family.slot i).π u))) v =
      _ • (A i).projective.act (e.symm (e ((z.family.slot i).π u))) v
    change ∀ v, S.fixedLift i w v = (c : E) • (A i).linear.act u v at hc
    rw [he, hb, hc, e.symm_apply_apply, hr, ← mul_smul, ← Units.val_mul,
      ← mul_smul, ← Units.val_mul, inv_mul_cancel_right]

theorem extension_factor (g : z.slotStabilizer i) :
    ∃ c : Eˣ, ∀ v,
      (show ProjectiveRight E (z.localPerm i e h7).range (S.V i) from
        (S.extension i A e h7 l hl).τ).act ((z.localPerm i e h7).rangeRestrict g) v =
      (c : E) • S.fixedLift i g v :=
  S.image_factor i _ (letter_kernel i e h7) l hl g

end Letters
end GI.Vector.Affine.Frame.Selection.Presentation
