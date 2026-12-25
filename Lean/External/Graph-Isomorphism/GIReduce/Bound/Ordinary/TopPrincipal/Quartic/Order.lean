module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Extension
public import GITheory.Abelian.Realize.Permutation
public import GITheory.Group.Height.Proper.Power
public import GITheory.Group.Height.Outer.Order.Exceptional

@[expose] public section

/-!
# Width of uncompressed slots under explicit classification

Every active factor is a quotient of the original chief upper group.
The exceptional and classical generator estimates and the alternating
outer order therefore control each local projective action separately.
-/

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Simple GI.Bound.CurrentTop

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

theorem slot_section (x : C.activeSlots) : IsSection N.G (C.activeSeries.slotType x) := by
  rcases x with ⟨j,y⟩
  let f : C.activeSeries.M j.val →* C.activeSeries.T j.val :=
    MonoidHom.mk' (fun t => t y) (fun _ _ => rfl)
  refine ⟨C.activeSeries.upper j.val,f.comp (C.activeSeries.project j.val),?_⟩
  intro t
  obtain ⟨u,hu⟩ := C.activeSeries.onto j.val (fun _ => t)
  exact ⟨u,congrArg f hu⟩

theorem factor_aut_order {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T] [Finite T]
    (main : GI.CFSG.Factors) (ht : EmbedsSym d T) {k : ℕ} (hk : 20282 ≤ k) :
    Nat.card (MulAut T) ≤ 2 ^ (k * eta d) := by
  have hcard := Nat.pow_le_pow_left (Abelian.Realize.section_order ht) k
  rw [← pow_mul,mul_comm (eta d)] at hcard
  refine le_trans ?_ hcard
  by_cases ha : NaturalAlternating T
  · have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Simple.inner T)
    rw [← Nat.card_congr
      (show T ≃* Simple.inner T from MonoidHom.ofInjective conj_injective).toEquiv] at h
    change Nat.card (MulAut T) = Nat.card (Outer T) * Nat.card T at h
    rw [h,ha.outer_card]
    have htwo : 2 ≤ Nat.card T := Finite.one_lt_card
    exact (Nat.mul_le_mul_right _ htwo).trans
      ((pow_two _).symm.le.trans (Nat.pow_le_pow_right Nat.card_pos ((by decide : 2 ≤ 20282).trans hk)))
  have extend {a : ℕ} (h : Nat.card (MulAut T) ≤ Nat.card T ^ a) (hle : a ≤ k) :
      Nat.card (MulAut T) ≤ Nat.card T ^ k := h.trans (Nat.pow_le_pow_right Nat.card_pos hle)
  exact extend (main.aut_power ha) hk

variable [Nontrivial N.V] (E : Type) [Field E] [Algebra N.powerBase.K E]

noncomputable abbrev refined := C.refinement.system.change E

theorem refined_order (main : GI.CFSG.Factors) (hg : GammaHat d N.G)
    (x : C.activeSlots) :
    Nat.card (ProjectiveImage.image ((Join.moving (π := C.activePerm)
      (C.refined E)).slotAction x)).range ≤ 2 ^ (20282 * eta d) :=
  (Join.Quartic.order_le (π := C.activePerm) C.refinement.system E x).trans
    ((C.native_order x).trans (factor_aut_order main (hg.2 _ (C.slot_section x)) le_rfl))

end GI.Vector.Affine.Frame.Chief
