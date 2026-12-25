module

public import GITheory.Group.Height.Outer.PSp.Recognize.Frame

@[expose] public section

/-!
# The fixed part of the displacement space

Every conjugate transports the fixed part of the displacement space.
This subspace is totally isotropic, so its dimension is at most half
the dimension of the symplectic space.
-/

namespace GI.Height.OuterBudget.Symp.Recognize

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

open Module Submodule


variable {g a : Sp ℓ} {x : E × E}

def delta (g : Sp ℓ) : Module.End F (E × E) := g.val.toLinearMap - LinearMap.id

theorem delta_apply (g : Sp ℓ) (v : E × E) : delta g v = g.val v - v := rfl

theorem apply_delta (g : Sp ℓ) (v : E × E) : g.val v = v + delta g v :=
  (add_sub_cancel _ _).symm

def radical (g : Sp ℓ) : Submodule F (E × E) :=
  LinearMap.ker (delta g) ⊓ LinearMap.range (delta g)

theorem mem_radical : x ∈ radical g ↔ g.val x = x ∧ ∃ y, delta g y = x := by
  change (g.val x - x = 0 ∧ _) ↔ _
  rw [sub_eq_zero]
  rfl

theorem range_perp : LinearMap.range (delta g) ≤ perp ℓ (LinearMap.ker (delta g)) := by
  rintro _ ⟨v,rfl⟩
  refine mem_perp.mpr (fun w hw => ?_)
  have hw' : g.val w = w := sub_eq_zero.mp hw
  have he := preserve g w v
  rw [hw',apply_delta g v,pair_add] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

theorem radical_perp : radical g ≤ perp ℓ (radical g) := by
  intro v hv
  exact mem_perp.mpr fun w hw => mem_perp.mp (range_perp hv.2) w hw.1

theorem conjugate_delta (k : Sp ℓ) (he : k*g = a*k) (v : E × E) :
    delta a (k.val v) = k.val (delta g v) := by
  rw [delta_apply,delta_apply,map_sub,← Symplectic.mul_apply,← he,Symplectic.mul_apply]

theorem transport (k : Sp ℓ) (he : k*g = a*k) (hx : x ∈ radical g) :
    k.val x ∈ radical a := by
  obtain ⟨hx,hx',rfl⟩ := mem_radical.mp hx
  exact mem_radical.mpr ⟨by rw [← Symplectic.mul_apply,← he,Symplectic.mul_apply,hx],
    k.val hx',conjugate_delta k he _⟩

theorem map_radical (k : Sp ℓ) (he : k*g = a*k) :
    (radical g).map k.val.toLinearMap = radical a := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact transport k he hx
  intro x hx
  have hi : k⁻¹*a = g*k⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,he,mul_inv_cancel_right]
  exact ⟨_,transport k⁻¹ hi hx,k.val.apply_symm_apply _⟩

theorem conjugate_rank (h : IsConj g a) :
    finrank F (radical a) = finrank F (radical g) := by
  obtain ⟨k,hk⟩ := isConj_iff.mp h
  rw [← map_radical k (mul_inv_eq_iff_eq_mul.mp hk),LinearEquiv.finrank_map_eq]

variable [Module.Finite F E]

theorem rank_half (hℓ : ℓ 1 = 1) (g : Sp ℓ) : finrank F (radical g) ≤ finrank F E := by
  have h := Submodule.finrank_mono (radical_perp (g := g))
  rw [perp_rank hℓ] at h
  omega

end GI.Height.OuterBudget.Symp.Recognize
