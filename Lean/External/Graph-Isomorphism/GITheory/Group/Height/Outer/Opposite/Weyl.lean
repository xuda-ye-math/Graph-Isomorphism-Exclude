module

public import GITheory.Group.Height.Outer.Opposite.Basic

@[expose] public section

/-!
# The remaining action on a Weyl generator

Once the two subgroups are fixed pointwise, the discrepancy on a
generator normalizing the second subgroup centralizes it. For a
self-centralizing torus this discrepancy is a torus element. Two
automorphisms therefore commute on the generator and on the group.
-/

namespace GI.Height.OuterBudget.Opposite

open Subgroup

variable {G : Type*} [Group G] {U H : Subgroup G} {w : G}

theorem weyl_discrepancy (a : MulAut G) (ha : ∀ x ∈ H, a x = x)
    (hw : w ∈ normalizer H) : w⁻¹ * a w ∈ centralizer (H : Set G) := by
  apply mem_centralizer_iff.mpr
  intro h hh
  have he : MulAut.conj (a w) h = MulAut.conj w h := by
    have h₁ := ha _ ((hw h).mp hh)
    rw [map_mul,map_mul,map_inv,ha h hh] at h₁
    exact h₁
  have hm : MulAut.conj (w⁻¹ * a w) h = h := by
    rw [map_mul,map_inv,MulAut.mul_apply,he,MulAut.inv_apply]
    exact MulEquiv.symm_apply_apply _ _
  exact (mul_inv_eq_iff_eq_mul.mp hm).symm

theorem weyl_commute [IsMulCommutative H] (a b : MulAut G)
    (au : ∀ x ∈ U, a x = x) (bu : ∀ x ∈ U, b x = x)
    (ah : ∀ x ∈ H, a x = x) (bh : ∀ x ∈ H, b x = x)
    (hw : w ∈ normalizer H) (hc : centralizer (H : Set G) ≤ H)
    (gen : ∀ t : MulAut G, (∀ x ∈ U, t x = x) → (∀ x ∈ H, t x = x) → t w = w → t = 1) :
    a * b = b * a := by
  have ha := hc (weyl_discrepancy a ah hw)
  have hb := hc (weyl_discrepancy b bh hw)
  have hab : (a*b) w = (b*a) w := by
    have he (f e : MulAut G) (hf : ∀ x ∈ H, f x = x) (he : w⁻¹ * e w ∈ H) :
        (f * e) w = w * ((w⁻¹ * f w) * (w⁻¹ * e w)) := by
      rw [← mul_assoc,mul_inv_cancel_left,← hf _ he,← map_mul,mul_inv_cancel_left]
      rfl
    rw [he a b ah hb,he b a bh ha,setLike_mul_comm ha hb]
  apply inv_mul_eq_one.mp
  apply gen
  · intro x hx
    rw [MulAut.mul_apply,MulAut.inv_apply,MulEquiv.symm_apply_eq]
    simp only [MulAut.mul_apply,au x hx,bu x hx]
  · intro x hx
    rw [MulAut.mul_apply,MulAut.inv_apply,MulEquiv.symm_apply_eq]
    simp only [MulAut.mul_apply,ah x hx,bh x hx]
  rw [MulAut.mul_apply,← hab,MulAut.inv_apply]
  exact MulEquiv.symm_apply_apply _ _

theorem weyl_derived {d : ℕ} [IsCyclic H] (hd : 1 ≤ d)
    (hu : ∀ a : pair U H, a ∈ Subgroup.derivedSeries (pair U H) d → ∀ x ∈ U, a.val x = x)
    (hw : ∀ h ∈ H, w*h*w⁻¹ = h⁻¹) (hc : centralizer (H : Set G) ≤ H)
    (gen : ∀ a : MulAut G, (∀ x ∈ U, a x = x) → (∀ x ∈ H, a x = x) → a w = w → a = 1) :
    Subgroup.derivedSeries (pair U H) (d+1) = ⊥ := by
  let _ : IsMulCommutative H := IsCyclic.isMulCommutative
  have hn : w ∈ normalizer H := by
    apply mem_normalizer_iff_map_conj_eq.mpr
    ext h
    constructor
    · rintro ⟨x,hx,rfl⟩
      change w*x*w⁻¹ ∈ H
      exact (hw x hx).symm ▸ H.inv_mem hx
    intro hh
    exact ⟨h⁻¹,H.inv_mem hh,(hw _ (H.inv_mem hh)).trans (inv_inv h)⟩
  have ht (a : pair U H) (ha : a ∈ Subgroup.derivedSeries (pair U H) d) :
      ∀ x ∈ H, a.val x = x :=
    commutator_right a (Subgroup.derivedSeries_antitone _ hd ha)
  rw [Subgroup.derivedSeries_succ,commutator_eq_bot_iff_le_centralizer]
  intro a ha
  apply mem_centralizer_iff.mpr
  intro b hb
  exact Subtype.ext (weyl_commute b.val a.val (hu b hb) (hu a ha) (ht b hb) (ht a ha) hn hc gen)

end GI.Height.OuterBudget.Opposite
