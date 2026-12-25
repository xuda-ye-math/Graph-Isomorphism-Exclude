module

public import GITheory.Auxiliary.Common.Labels

@[expose] public section

/-!
# The algebra of corrections over the identity permutation

Intersect the physical algebra with the first operator algebra.
The image of this intersection accounts for all units above the
identity, including after any further history restriction.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)

abbrev physical := A.coeff.comap R.D.val

def onKernel : R.physical A →ₐ[F] M :=
  R.right.comp (R.physical A).val

abbrev kernel := (R.onKernel A).range

theorem kernel_iff (z : M) :
    z ∈ R.kernel A ↔ ∃ a : R.D, a.val ∈ A.coeff ∧ R.right a = z := by
  exact ⟨fun ⟨a,he⟩ => ⟨a.val,a.property,he⟩,fun ⟨a,h,he⟩ => ⟨⟨a,h⟩,he⟩⟩

theorem kernel_onto : Function.Surjective (R.onKernel A).rangeRestrict := by
  rintro ⟨z,a,h⟩
  exact ⟨a,Subtype.ext h⟩

namespace Supports

variable {R A} (s : R.Supports A)

include s in
theorem represent {p : Mˣ} {t : A.Pair} (hp : R.Rel A t p) :
    ∃ d : R.D, d.val = (A.matrix t).val ∧ R.right d = p.val := by
  have he := (s.criterion (A.mat_mem _)).mpr ⟨p.val,hp.symm⟩
  let d : R.D := ⟨_,he⟩
  exact ⟨d,rfl,R.faithful ((R.at_x d).trans hp)⟩

include s in
theorem kernel_of_label {p : Mˣ} (hp : R.Label A 1 p) : p.val ∈ R.kernel A := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨d,hd,he⟩ := s.represent hu
  exact (R.kernel_iff _ _).mpr ⟨d,by rw [hd,A.correction]; exact extend_mem _,he⟩

end Supports

variable [Module.Finite F R.D] [Finite M]

set_option synthInstance.maxHeartbeats 80000 in
theorem label_of_kernel {p : Mˣ} (h : p.val ∈ R.kernel A) : R.Label A 1 p := by
  let π : R.physical A →ₐ[F] R.kernel A := (R.onKernel A).rangeRestrict
  have heπ : Function.Surjective π.toRingHom := R.kernel_onto A
  obtain ⟨u,hu⟩ := units_surjective (A := ↥(R.physical A)) (B := ↥(R.kernel A)) F π.toRingHom heπ (restrictUnit (R.kernel A) p h)
  let f : R.physical A →ₐ[F] A.coeff :=
    R.D.val.comp (R.physical A).val |>.codRestrict A.coeff (fun z => z.property)
  let v := Units.map f.toMonoidHom u
  have he : R.right u.val.val = p.val := congrArg Subtype.val hu
  refine ⟨v,?_⟩
  rw [Rel,A.correction,← he,R.at_x]
  rfl

theorem Supports.kernel_unit {R : Regular F V M} [Module.Finite F R.D]
    (s : R.Supports A) (p : Mˣ) : R.Label A 1 p ↔ p.val ∈ R.kernel A :=
  ⟨s.kernel_of_label,R.label_of_kernel A⟩

end Regular

end GI.Auxiliary.Common
