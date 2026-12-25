module

public import GITheory.Group.Height.Outer.Wilson.Kernel.Basic
public import Mathlib.Algebra.CharP.Two

@[expose] public section

/-!
# The square layer and its stabilizer

The twisted norm sends a parameter to the parameter of its square.
Its inverse on the nonzero elements is the twisted parameter divided
by the original parameter. In particular the second layer and the
first layer have the same point stabilizers away from the identity.
-/

namespace GI.Wilson.RootData

variable {G I F : Type*} [Group G] [Field F]
    {H : Subgroup G} {X : I → Subgroup G} {τ : F ≃+* F} (w : RootData H X τ)

include w in
theorem norm_hit (b : F) (hb : b ≠ 0) : ∃ a : F, a ≠ 0 ∧ a * τ a = b := by
  have ht := (map_ne_zero τ).mpr hb
  refine ⟨τ b / b,div_ne_zero ht hb,?_⟩
  rw [map_div₀,w.twist,div_mul_div_comm,pow_two,mul_comm b (τ b),← mul_assoc]
  exact mul_div_cancel_left₀ _ (mul_ne_zero ht hb)

include w in
theorem norm_ne (r : F) (hr : r ≠ 1) : r * τ r ≠ 1 := by
  intro he
  apply hr
  calc
    r = (r * τ r) * r := by rw [he,one_mul]
    _ = τ (r * τ r) := by rw [map_mul,w.twist,pow_two,mul_comm r (τ r),mul_assoc]
    _ = 1 := by rw [he,map_one]

theorem second (i : I) (b c : F) : w.x i 0 b * w.x i 0 c = w.x i 0 (b+c) := by
  rw [w.mul,zero_add,zero_mul,add_zero]

theorem second_trivial (i : I) {b : F} (hb : b ≠ 0) (he : w.x i 0 b = 1) (c : F) :
    w.x i 0 c = 1 := by
  by_cases hc : c = 0
  · rw [hc,w.zero]
  obtain ⟨a,ha,ha'⟩ := w.norm_hit (c/b) (div_ne_zero hc hb)
  obtain ⟨h,hh⟩ := w.onto i (Units.mk0 a ha)
  have hs := w.scale i h 0 b
  rw [hh,Units.val_mk0,ha',div_mul_cancel₀ _ hb,mul_zero,he,mul_one,mul_inv_cancel] at hs
  exact hs.symm

theorem fixes_iff (i : I) (h : H) {g : G} (hg : g ∈ X i) (hn : g ≠ 1) :
    h.val * g * h.val⁻¹ = g ↔ w.χ i h = 1 := by
  refine ⟨fun he => ?_,fun hh => w.fixes i h hh hg⟩
  obtain ⟨a,b,rfl⟩ := (w.mem i g).mp hg
  rw [w.scale] at he
  by_contra hh
  have hr : (w.χ i h).val ≠ 1 := fun he => hh (Units.ext he)
  have ha : a = 0 := by
    by_contra ha'
    exact hr (mul_right_cancel₀ ha' ((w.first i _ _ _ _ he).trans (one_mul a).symm))
  subst a
  rw [mul_zero] at he
  have hb : b ≠ 0 := fun h => hn (h.symm ▸ w.zero i)
  let r := (w.χ i h).val
  have hd : r * τ r * b - b ≠ 0 :=
    sub_ne_zero.mpr (fun hd => w.norm_ne r hr (mul_right_cancel₀ hb (hd.trans (one_mul b).symm)))
  apply hn
  refine w.second_trivial i hd ?_ b
  rw [sub_eq_add_neg,← w.second,he,w.second,add_neg_cancel,w.zero]

variable [CharP F 2]

theorem square (i : I) (a b : F) : w.x i a b ^ 2 = w.x i 0 (a * τ a) := by
  rw [pow_two,w.mul,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add]

theorem square_hit (i : I) (b : F) : ∃ a, w.x i a 0 ^ 2 = w.x i 0 b := by
  by_cases hb : b = 0
  · exact ⟨0,by rw [hb,w.square,zero_mul]⟩
  obtain ⟨a,_,ha⟩ := w.norm_hit b hb
  exact ⟨a,by rw [w.square,ha]⟩

end GI.Wilson.RootData
