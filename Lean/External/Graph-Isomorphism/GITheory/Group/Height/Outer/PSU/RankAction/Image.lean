module

public import GITheory.Group.Height.Outer.PSU.RankAction.Plane

@[expose] public section

/-!
# The two unitary root groups and their rank-one image

Dividing a skew coefficient by the chosen skew scalar gives a fixed
coefficient. This identifies the two root groups with the lower and
upper transvections in the plane. The exchange and every split torus
element are also in the plane.
-/

noncomputable section

namespace GI.Height.OuterBudget.Unitary.RankAction

open Matrix GI.Hermitian
open scoped MatrixGroups

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    (q : SU ι F →* T) (δ : F) (hd : δ ≠ 0) (hs : star δ = -δ)

def image : SL(2,fixed F) →* T := q.comp (plane ι δ hd hs)

theorem central_kernel (hk : q.ker ≤ Subgroup.center (SU ι F)) :
    (image q δ hd hs).ker ≤ Subgroup.center SL(2,fixed F) := by
  intro g hg
  have hc : plane ι δ hd hs g ∈ Subgroup.center (SU ι F) := hk hg
  apply Subgroup.mem_center_iff.mpr
  intro h
  apply plane_injective ι δ hd hs
  rw [map_mul,map_mul,Subgroup.mem_center_iff.mp hc]

theorem root_iff (u : T) :
    u ∈ root q ↔ ∃ x : fixed F, image q δ hd hs (lower x) = u := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h : star z = -z := by
      apply eq_neg_of_add_eq_zero_right
      rw [hz,zero_B,neg_zero]
    let x : fixed F := ⟨z/δ,show star (z/δ) = z/δ by rw [star_div₀,h,hs,neg_div_neg_eq]⟩
    refine ⟨x,?_⟩
    rw [image,MonoidHom.comp_apply,plane_lower]
    exact congrArg q (shift_eq_iff.mpr ⟨rfl,mul_div_cancel₀ z hd⟩)
  rintro ⟨x,rfl⟩
  rw [image,MonoidHom.comp_apply,plane_lower]
  exact ⟨_,_,rfl⟩

theorem opposite_iff (u : T) :
    u ∈ (root q).map (MulAut.conj (q (weyl ι δ hd hs))).toMonoidHom ↔
      ∃ x : fixed F, image q δ hd hs (upper x) = u := by
  have he (x : fixed F) : image q δ hd hs (upper x) =
      MulAut.conj (q (weyl ι δ hd hs)) (image q δ hd hs (lower (-x))) := by
    simp only [image,MonoidHom.comp_apply,plane_upper,MulAut.conj_apply,map_mul,map_inv]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨x,rfl⟩ := (root_iff q δ hd hs v).mp hv
    exact ⟨-x,by rw [he,neg_neg]; rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,(root_iff q δ hd hs _).mpr ⟨-x,rfl⟩,(he x).symm⟩

theorem weyl_mem : q (weyl ι δ hd hs) ∈ (image q δ hd hs).range := by
  let g : SL(2,fixed F) := ⟨!![0,1;-1,0],by simp [det_fin_two]⟩
  refine ⟨g,congrArg q ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [plane_apply,weyl_apply]
  simp [g]

theorem torus_mem (t : F) (ht : t ≠ 0) (hts : star t = t) :
    q (torus ι t ht hts) ∈ (image q δ hd hs).range := by
  let x : fixed F := ⟨t,hts⟩
  have hx : x ≠ 0 := fun h => ht (congrArg Subtype.val h)
  let g : SL(2,fixed F) := ⟨!![x⁻¹,0;0,x],by simp [det_fin_two,hx]⟩
  refine ⟨g,congrArg q ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [plane_apply,torus_apply]
  simp [g,x]
  field_simp

end GI.Height.OuterBudget.Unitary.RankAction
