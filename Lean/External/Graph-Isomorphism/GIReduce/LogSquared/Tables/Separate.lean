module

public import GIReduce.LogSquared.Tables.Listed

@[expose] public section

/-!
# Isolating one factor without splitting the presentation

All pure lifts fix every name, hence normalize each generated subproduct.
This gives a two-term decomposition of a lift, with no uniqueness required.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

theorem fixed_part (I : Finset (Fin k)) {g : G} (h : g ∈ τ.toPerm.ker) :
    (Subset.action τ).act I g = I := by
  ext i
  simp only [Subset.mem_act,(τ.ker_iff_fixed g).mp h,exists_eq_right]

theorem normalizes (I : Finset (Fin k)) (i : Fin k) :
    listGroup (F.gens i) ≤ Subgroup.normalizer (F.part I) := by
  intro g hg
  have h := F.fixed i hg
  apply Subgroup.mem_normalizer_iff''.mpr
  intro x
  constructor
  · intro hx
    have he := F.transport I g x hx
    rwa [fixed_part I h] at he
  intro hx
  have he := F.transport I g⁻¹ _ hx
  simpa only [fixed_part I (τ.toPerm.ker.inv_mem h),inv_inv,mul_assoc,
    mul_inv_cancel, mul_one, mul_inv_cancel_left] using he

theorem separate (z : Mark k j) {x : G} (hx : x ∈ F.part (upper z).val) :
    ∃ u ∈ listGroup (F.gens (slot z)), ∃ v ∈ F.part (lower z).val, u * v = x := by
  change x ∈ (F.part (upper z).val : Set G) at hx
  rw [F.join z,Subgroup.coe_mul_of_left_le_normalizer_right _ _ (F.normalizes _ _)] at hx
  exact hx

theorem mark_same (z : Mark k j) {g : G} (hg : g ∈ τ.toPerm.ker) :
    (markAction τ j).act z g = z :=
  ((markAction τ j).ker_iff_fixed _).mp (mark_fixed τ _ le_rfl _ hg) z

theorem orbit_lift (z : Mark k j) (x y : Fin n)
    (h : (F.tags ρ j).cell z x = (F.tags ρ j).cell z y) :
    ∃ u ∈ listGroup (F.gens (slot z)),
      (F.edges ρ j).tableAction.act ((F.edges ρ j).cell z x) u = (F.edges ρ j).cell z y := by
  obtain ⟨g,hg,hxy⟩ := (((F.tags ρ j).cell_eq z z x y).mp h).2
  obtain ⟨u,hu,v,hv,rfl⟩ := F.separate z hg
  refine ⟨u,hu,?_⟩
  have he : (F.edges ρ j).action.act z u = z := mark_same z (F.fixed _ hu)
  rw [Bundle.move,he,Bundle.cell_eq]
  exact ⟨rfl,v,hv,(ρ.act_mul x u v).symm.trans hxy⟩

end Parts
end Flags
end GI.LogSquared.Star
