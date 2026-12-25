module

public import GITheory.Group.Linear.Family.Restriction
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-!
# Joint action on a normal subgroup of the ambient group

Pass characteristic subgroups up through the actual inclusion, and
pass invariance under individual lifts to their generated subgroup.
-/

namespace GI.Quartic.Residual

open GI.Linear Subgroup

variable {G : Type*} [Group G] (K : Subgroup G) (C : Subgroup K)

theorem normal [(C.map K.subtype).Normal] (A : Subgroup C) (ha : A.Characteristic) :
    ((A.map C.subtype).map K.subtype).Normal := by
  constructor
  rintro _ ⟨_,⟨a,hx,rfl⟩,rfl⟩ g
  let e := C.equivMapOfInjective K.subtype K.subtype_injective
  let v : MulAut (C.map K.subtype) := MulAut.conjNormal g
  let u : MulAut C := (e.trans v).trans e.symm
  have hu : u a ∈ A := (characteristic_iff_map_le.mp ha u) (mem_map_of_mem _ hx)
  refine ⟨(u a).val,⟨u a,hu,rfl⟩,?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (v (e a)))

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U] {ι : Type*}
    (σ : K →* (U ≃ₗ[F] U)) (L : ι → Subgroup C)

def family (i : ι) : L i →* (U ≃ₗ[F] U) :=
  σ.comp (C.subtype.comp (L i).subtype)

theorem invariant [Fintype ι] {W : Submodule F U}
    (hw : Family.Invariant Finset.univ (family K C σ L) W) :
    ∀ g ∈ (⨆ i, L i).map C.subtype, ∀ x ∈ W, σ g x ∈ W := by
  rintro _ ⟨g,hg,rfl⟩
  refine iSup_induction L (C := fun y => ∀ x ∈ W, σ (C.subtype y) x ∈ W) hg ?_ ?_ ?_
  · exact fun i y hy => hw i (Finset.mem_univ i) ⟨y,hy⟩
  · rw [map_one,map_one]
    exact fun _ h => h
  intro x y hx hy a ha
  rw [map_mul,map_mul,mul_apply_eq_comp]
  exact hx _ (hy _ ha)

theorem active [Fintype ι] (hf : Function.Injective σ) [∀ i, Nontrivial (L i)] :
    Family.Active Finset.univ (family K C σ L) := by
  intro i _ he
  obtain ⟨x,hx⟩ := exists_ne (1 : L i)
  have hi := (hf.comp C.subtype_injective).comp (L i).subtype_injective
  exact hx (hi ((DFunLike.congr_fun he x).trans (map_one (family K C σ L i)).symm))

theorem restrict_active [Fintype ι] [∀ i, Nontrivial (L i)] {W : Submodule F U}
    (hw : Family.Invariant Finset.univ (family K C σ L) W)
    (hfix : ∀ g ∈ (⨆ i, L i).map C.subtype, (∀ x ∈ W, σ g x = x) → g = 1) :
    Family.Active Finset.univ hw.restrict := by
  intro i hi he
  obtain ⟨x,hx⟩ := exists_ne (1 : L i)
  have hm : x.val ∈ ⨆ i, L i := le_iSup L i x.property
  have hy : C.subtype x.val = 1 := by
    apply hfix _ (mem_map_of_mem _ hm)
    intro a ha
    exact (hw.restrict_apply hi x ⟨a,ha⟩).symm.trans
      (congrArg (fun p : L i →* (W ≃ₗ[F] W) => (p x ⟨a,ha⟩).val) he)
  exact hx (Subtype.ext (Subtype.ext hy))

end GI.Quartic.Residual
