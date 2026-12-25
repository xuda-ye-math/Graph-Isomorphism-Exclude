module

public import GITheory.Group.Height.Outer.PSU.Matrix.Groups
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Powers of unitary translations

The p-th power of a translation belongs to the central root group.
The latter has exponent dividing p. This gives a uniform exponent
bound for translations in every quotient and in characteristic two.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]

theorem shift_pow (x : ι → F) (z : F) (hx : Admissible x z) (n : ℕ) :
    ∃ y t, ∃ hy : Admissible y t, shift x z hx ^ n = shift y t hy ∧
      y = (n : F) • x ∧ (x = 0 → t = (n : F) * z) := by
  induction n with
  | zero =>
    exact ⟨0,0,admissible_zero,by rw [pow_zero,shift_zero],by simp,by simp⟩
  | succ n ih =>
    obtain ⟨y,t,hy,he,h₁,h₂⟩ := ih
    refine ⟨_,_,hy.mul hx,by rw [pow_succ,he,shift_mul],?_,?_⟩
    · rw [h₁,Nat.cast_succ,add_smul,one_smul]
    intro h
    rw [h₂ h,h,B_zero,sub_zero,Nat.cast_succ,add_mul,one_mul]

variable (q : SU ι F →* T) {p : ℕ} [CharP F p]

theorem translations_pow {g : T} (hg : g ∈ translations q) : g ^ p ∈ root q := by
  obtain ⟨x,z,hx,rfl⟩ := hg
  obtain ⟨y,t,hy,he,h₁,_⟩ := shift_pow x z hx p
  rw [CharP.cast_eq_zero F p,zero_smul] at h₁
  subst y
  exact ⟨t,hy,by rw [← map_pow,he]⟩

theorem root_pow {g : T} (hg : g ∈ root q) : g ^ p = 1 := by
  obtain ⟨z,hz,rfl⟩ := hg
  obtain ⟨y,t,hy,he,h₁,h₂⟩ := shift_pow _ z hz p
  have hz' := h₂ rfl
  rw [CharP.cast_eq_zero F p,zero_mul] at hz'
  rw [smul_zero] at h₁
  rw [← map_pow,he,shift_eq_one_iff.mpr ⟨h₁,hz'⟩,map_one]

theorem translations_isPGroup : IsPGroup p (translations q) := by
  intro g
  refine ⟨2,Subtype.ext ?_⟩
  rw [Subgroup.coe_pow,Subgroup.coe_one,pow_two,pow_mul]
  exact root_pow q (translations_pow q g.property)

theorem root_isPGroup : IsPGroup p (root q) := by
  intro g
  refine ⟨1,Subtype.ext ?_⟩
  rw [Subgroup.coe_pow,Subgroup.coe_one,pow_one]
  exact root_pow q g.property

theorem H_isPGroup : IsPGroup p (H ι F) := translations_isPGroup _

theorem U_isPGroup : IsPGroup p (U ι F) := root_isPGroup _

end GI.Height.OuterBudget.Unitary
