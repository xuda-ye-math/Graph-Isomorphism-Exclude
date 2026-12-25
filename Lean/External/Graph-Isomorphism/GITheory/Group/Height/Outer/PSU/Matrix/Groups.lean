module

public import GITheory.Group.Height.Outer.PSU.Matrix.Law

@[expose] public section

/-!
# Translation and central root groups in unitary quotients

The subgroups are defined by their matrix coordinates in any homomorphic
image. These coordinates also describe the groups in the original cover.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    (q : SU ι F →* T)

def translations : Subgroup T where
  carrier := {g | ∃ x z h, q (shift x z h) = g}
  one_mem' := ⟨0,0,admissible_zero,by rw [shift_zero,map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨x,z,hx,rfl⟩ ⟨y,t,hy,rfl⟩
    exact ⟨_,_,hx.mul hy,by rw [← map_mul,shift_mul]⟩
  inv_mem' := by
    rintro _ ⟨x,z,hx,rfl⟩
    exact ⟨_,_,hx.inv,by rw [← map_inv,shift_inv]⟩

theorem mem_translations (g : T) :
    g ∈ translations q ↔ ∃ x z h, q (shift x z h) = g := Iff.rfl

def root : Subgroup T where
  carrier := {g | ∃ z h, q (shift 0 z h) = g}
  one_mem' := ⟨0,admissible_zero,by rw [shift_zero,map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨z,hz,rfl⟩ ⟨t,ht,rfl⟩
    have hm : Admissible (0 : ι → F) (z+t) := by simpa using hz.mul ht
    refine ⟨_,hm,?_⟩
    rw [← map_mul,shift_mul]
    exact congrArg q (shift_eq_iff.mpr (by simp))
  inv_mem' := by
    rintro _ ⟨z,hz,rfl⟩
    have hi : Admissible (0 : ι → F) (star z) := by simpa using hz.inv
    refine ⟨_,hi,?_⟩
    rw [← map_inv,shift_inv]
    exact congrArg q (shift_eq_iff.mpr (by simp))

theorem mem_root (g : T) : g ∈ root q ↔ ∃ z h, q (shift 0 z h) = g := Iff.rfl

theorem root_le_translations : root q ≤ translations q := by
  rintro _ ⟨z,h,rfl⟩
  exact ⟨0,z,h,rfl⟩

noncomputable abbrev H (ι F : Type*) [Field F] [StarRing F] [Fintype ι] :=
  translations (MonoidHom.id (SU ι F))

noncomputable abbrev U (ι F : Type*) [Field F] [StarRing F] [Fintype ι] :=
  root (MonoidHom.id (SU ι F))

theorem mem_H (g : SU ι F) : g ∈ H ι F ↔ ∃ x z h, shift x z h = g := Iff.rfl

theorem mem_U (g : SU ι F) : g ∈ U ι F ↔ ∃ z h, shift 0 z h = g := Iff.rfl

theorem U_le_H : U ι F ≤ H ι F := root_le_translations _

theorem map_H : (H ι F).map q = translations q := by
  ext g
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,z,h,rfl⟩ := (mem_H u).mp hu
    exact ⟨x,z,h,rfl⟩
  rintro ⟨x,z,h,rfl⟩
  exact ⟨_,(mem_H _).mpr ⟨x,z,h,rfl⟩,rfl⟩

theorem map_U : (U ι F).map q = root q := by
  ext g
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨z,h,rfl⟩ := (mem_U u).mp hu
    exact ⟨z,h,rfl⟩
  rintro ⟨z,h,rfl⟩
  exact ⟨_,(mem_U _).mpr ⟨z,h,rfl⟩,rfl⟩

theorem root_commutes {g k : T} (hg : g ∈ root q) (hk : k ∈ translations q) :
    Commute g k := by
  obtain ⟨z,hz,rfl⟩ := hg
  obtain ⟨x,t,ht,rfl⟩ := hk
  change _ * _ = _ * _
  rw [← map_mul,← map_mul,shift_mul,shift_mul]
  exact congrArg q (shift_eq_iff.mpr (by simp [add_comm]))

end GI.Height.OuterBudget.Unitary
