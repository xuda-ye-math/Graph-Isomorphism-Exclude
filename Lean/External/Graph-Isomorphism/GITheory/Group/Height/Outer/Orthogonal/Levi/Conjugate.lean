module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Axis
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# Conjugating a normal p-subgroup by complementary isometries

A complementary isometry normalizes the derived orthogonal group
and preserves the axis. Every conjugate of a p-subgroup normalized
by the axis stabilizer therefore lies in any Sylow subgroup that
preserves that axis.
-/

namespace GI.Height.OuterBudget.Quad.Levi

open GI.Orthogonal Subgroup

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z} {k : Z ≃ₗ[F] Z}

def changeFrame (hk : k ∈ group R) : MulAut (Omega R) :=
  (Omega R).normalizerMonoidHom
    ⟨(block k)⁻¹,normalizer_commutator_ge_left _ _ ((group _).inv_mem (block_mem hk))⟩

theorem change_apply (hk : k ∈ group R) (g : Omega R) (x : Model F Z) :
    block k ((changeFrame hk g).val x) = g.val (block k x) := by
  change block k (((block k)⁻¹ * g.val * (block k)⁻¹⁻¹) x) = _
  rw [inv_inv, ← mul_apply_eq_comp, ← mul_assoc, mul_inv_cancel_left]
  rfl

theorem change_axis (hk : k ∈ group R) :
    axis R ≤ (axis R).map (changeFrame hk).toMonoidHom := by
  intro g hg
  obtain ⟨a,rfl⟩ := (changeFrame hk).surjective g
  obtain ⟨c,hc,he⟩ := (mem_axis _).mp hg
  refine ⟨a,(mem_axis a).mpr ⟨c,hc,?_⟩,rfl⟩
  have hf := congrArg (block k) he
  rw [change_apply, map_smul, show block k (left F Z) = left F Z by
    simp [block_apply, left]] at hf
  exact hf

variable {p : ℕ} (M : Subgroup (Omega R)) (hp : IsPGroup p M)
    (hn : axis R ≤ normalizer (M : Set (Omega R)))
    (S : Sylow p (Omega R)) (hs : ∀ g ∈ S.toSubgroup, g.val (left F Z) = left F Z)

include hs in
theorem sylow_axis : S.toSubgroup ≤ axis R := by
  intro g hg
  exact ⟨1,one_ne_zero,(hs g hg).trans (one_smul F _).symm⟩

include hp hn hs in
theorem contained : M ≤ S.toSubgroup := by
  have h := (sylow_axis S hs).trans hn
  exact sup_eq_right.mp (S.maximal_isPGroup.eq_of_ge (hp.to_sup_of_normal_left' S.isPGroup h) le_sup_right)

include hp hn hs in
theorem change_contained (hk : k ∈ group R) :
    M.map (changeFrame hk).toMonoidHom ≤ S.toSubgroup := by
  apply contained _ (hp.map _) _ S hs
  rw [← map_equiv_normalizer_eq]
  exact (change_axis hk).trans (map_mono hn)

end GI.Height.OuterBudget.Quad.Levi
