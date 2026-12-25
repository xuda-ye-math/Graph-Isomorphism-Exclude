module

public import GITheory.Group.Height.Outer.Orthogonal.Field.Coordinates
public import GITheory.Group.Simple.Outer

@[expose] public section

/-!
# Inner representatives fixing the two axes

The ordered axis condition is read directly from normalizers. The
derived isometries of the complement and the square scalar torus act
on the affine coordinates through such representatives.
-/

noncomputable section

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    {R : QuadraticForm F Z}

def blockHom : (Z ≃ₗ[F] Z) →* (Model F Z ≃ₗ[F] Model F Z) :=
  MonoidHom.mk' block block_mul

theorem block_derived {g : Z ≃ₗ[F] Z} (hg : g ∈ ⁅group R,group R⁆) : block g ∈ Omega R := by
  have hm : (group R).map blockHom ≤ group (form R) := by
    rintro _ ⟨k,hk,rfl⟩
    exact block_mem hk
  have h := Subgroup.mem_map_of_mem blockHom hg
  rw [Subgroup.map_commutator] at h
  exact Subgroup.commutator_mono hm hm h

variable [Finite F] [Finite Z] (hr : Regular R) (q : Omega R →* T)
    (hk : q.ker ≤ Subgroup.center (Omega R))

include hk in
theorem conj_pair_iff (g : Omega R) : MulAut.conj (q g) ∈ pair hr q ↔
    (∃ c : F, c ≠ 0 ∧ g.val (left F Z) = c • left F Z) ∧
    (∃ d : F, d ≠ 0 ∧ g.val (right F Z) = d • right F Z) := by
  erw [mem_pair,← Subgroup.mem_normalizer_iff_map_conj_eq,← Subgroup.mem_normalizer_iff_map_conj_eq,
    translations_normalizer_iff hr q hk,mem_axis,other,axisRoot_normalizer_iff hr q hk]
  obtain ⟨c,hc,he⟩ := flip_left hr
  rw [he,map_smul]
  refine and_congr_right fun _ => ?_
  exact exists_congr fun d => and_congr_right fun _ => by
    rw [smul_comm d c,smul_right_inj hc]

theorem coord_conj (g : Omega R) (h : MulAut.conj (q g) ∈ pair hr q)
    {x y : Z} (he : g.val * shear R x 1 = shear R y 1 * g.val) :
    coord hr q hk ⟨MulAut.conj (q g),h⟩ x = y := by
  apply shift_projective hr q hk
  change q (shift hr _) = q (shift hr _)
  rw [← on_shift]
  change q g * q (shift hr x) * (q g)⁻¹ = q (shift hr y)
  rw [mul_inv_eq_iff_eq_mul,← map_mul,← map_mul]
  exact congrArg q (Subtype.ext he)

theorem block_action (g : Z ≃ₗ[F] Z) (hg : g ∈ ⁅group R,group R⁆) :
    ∃ a : pair hr q, a.val ∈ inner T ∧ ∀ x, coord hr q hk a x = g x := by
  let b : Omega R := ⟨block g,block_derived hg⟩
  have h : MulAut.conj (q b) ∈ pair hr q := by
    rw [conj_pair_iff hr q hk]
    exact ⟨⟨1,one_ne_zero,by simp [b,block_apply,left]⟩,
      ⟨1,one_ne_zero,by simp [b,block_apply,right]⟩⟩
  refine ⟨⟨_,h⟩,⟨q b,rfl⟩,fun x => coord_conj hr q hk b h ?_⟩
  exact block_shear (Subgroup.commutator_le_self _ hg) x

theorem square_action (c : Fˣ) :
    ∃ a : pair hr q, a.val ∈ inner T ∧ ∀ x, coord hr q hk a x = (c.val^2) • x := by
  let b : Omega R := ⟨scale Z (c^2),scale_sq R c⟩
  have h : MulAut.conj (q b) ∈ pair hr q := by
    rw [conj_pair_iff hr q hk]
    exact ⟨⟨_,(c^2).ne_zero,by simp [b,scale_apply,left]⟩,
      ⟨_,((c^2)⁻¹).ne_zero,by simp [b,scale_apply,right]⟩⟩
  refine ⟨⟨_,h⟩,⟨q b,rfl⟩,fun x => coord_conj hr q hk b h ?_⟩
  change scale Z (c^2) * shear R x 1 = _
  rw [scale_shear,shear_scalar,mul_one]
  rfl

end GI.Height.OuterBudget.Quad
