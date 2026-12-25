module

public import GITheory.Group.Height.Outer.PSU.Normalize.Opposition

@[expose] public section

/-!
# Translations reach every opposite root

The Weyl element takes the distinguished line to the first line.
Normalizing the first coordinate of any transverse vector supplies
an admissible pair and hence the required translation.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

open Subgroup

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    (q : SU ι F →* T)

theorem ray_turn {g k : SU ι F} {c : F} (hc : c ≠ 0)
    (hg : g.val (e ι F) = c • k.val (e ι F)) :
    turn (root q) (q g) = turn (root q) (q k) := by
  have hk : k⁻¹ * g ∈ parabolic ι F := by
    refine ⟨c, hc, ?_⟩
    rw [mul_apply, hg, map_smul, inv_apply]
  have he : turn (root q) (q (k⁻¹ * g)) = root q :=
    mem_normalizer_iff_map_conj_eq.mp (normalizes q hk)
  have h := congrArg (fun R => turn R (q k)) he
  rwa [← turn_mul, ← map_mul, mul_inv_cancel_left] at h

variable {δ : F} (hd : δ ≠ 0) (hs : star δ = -δ)

theorem weyl_axis :
    (weyl ι δ hd hs).val (e ι F) = δ⁻¹ • f ι F := by
  rw [weyl_apply]
  simp [f]

theorem opposite_transverse (hk : q.ker ≤ center (SU ι F)) {z : F} (hz : star z ≠ z) :
    ¬ turn (root q) (q (weyl ι δ hd hs)) ≤ normalizer (root q) := by
  apply transverse q hk hz
  rw [weyl_axis]
  simp [f, hd]

theorem orbit {g : SU ι F} (hg : (g.val (e ι F)).1 ≠ 0) :
    ∃ t : T, t ∈ normalizer (root q) ∧
      turn (root q) (q g) = turn (turn (root q) (q (weyl ι δ hd hs))) t := by
  have hi : form (g.val (e ι F)) (g.val (e ι F)) = 0 := by
    rw [preserve]
    simp [form]
  obtain ⟨x,w,h,he⟩ := chart hi hg
  refine ⟨q (shift x w h), normalizes q (shift_mem x w h), ?_⟩
  rw [← turn_mul, ← map_mul]
  apply ray_turn q (mul_ne_zero hg hd)
  rw [mul_apply, weyl_axis, map_smul, shift_f, smul_smul, mul_inv_cancel_right₀ hd]
  exact he

end GI.Height.OuterBudget.Unitary.Levi
