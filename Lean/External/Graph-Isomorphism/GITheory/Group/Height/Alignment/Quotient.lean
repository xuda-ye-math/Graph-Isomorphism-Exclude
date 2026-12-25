module

public import GITheory.Group.Height.Alignment.Expand

@[expose] public section

/-!
# The exact kernel of the expanded restoration quotient

The quotient retains the original top. Its top kernel is the direct
product of the local restoration children, including trivial entries.
-/

namespace GI.Height.Alignment.Schedule

open Function GI.Faithful.Linked Subgroup

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] [Finite G]
    {P : Projection G Q I X} {Φ : ℝ} (s : Schedule P Φ)

abbrev Restored := P.hull ⧸ s.denominator

noncomputable abbrev quotient : P.hull →* s.Restored := QuotientGroup.mk' s.denominator

noncomputable def top : s.Restored →* Q :=
  QuotientGroup.lift s.denominator P.read (fun _ h => s.denominator_le h)

theorem top_mk (x : P.hull) : s.top (s.quotient x) = P.read x := rfl

theorem top_onto : Surjective s.top := by
  intro q
  obtain ⟨g,rfl⟩ := P.read_onto q
  exact ⟨s.quotient g,rfl⟩

noncomputable def project : P.read.ker →* s.top.ker :=
  (s.quotient.comp P.read.ker.subtype).codRestrict s.top.ker fun x => x.property

theorem project_onto : Surjective s.project := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective s.denominator y
  exact ⟨⟨x,hy⟩,rfl⟩

theorem project_kernel : s.project.ker = s.removed := by
  ext x
  rw [MonoidHom.mem_ker,Subtype.ext_iff]
  exact (QuotientGroup.eq_one_iff x.val).trans (s.denominator_iff x)

noncomputable def record : P.read.ker →* ∀ i, s.links.Child i :=
  s.links.encode.comp (Copies.rows P)

theorem record_kernel : s.record.ker = s.removed := by
  change s.links.encode.ker.comap (Copies.rows P) = _
  rw [s.links.encode_ker]
  rfl

theorem record_onto [Finite I] : Surjective s.record :=
  s.links.encode_onto.comp (Copies.surjective P)

variable [Finite I]

noncomputable def kernelEquiv : s.top.ker ≃* ∀ i, s.links.Child i :=
  (QuotientGroup.quotientKerEquivOfSurjective _ s.project_onto).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (s.project_kernel.trans s.record_kernel.symm)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ s.record_onto))

theorem kernel_apply (x : P.read.ker) : s.kernelEquiv (s.project x) = s.record x := by
  let e := QuotientGroup.quotientKerEquivOfSurjective _ s.project_onto
  have he : s.project x = e (QuotientGroup.mk' s.project.ker x) := rfl
  rw [he,kernelEquiv,MulEquiv.trans_apply,show e = _ from rfl,MulEquiv.symm_apply_apply]
  rfl

theorem kernel_mass [Finite Q] [Finite X] [Fintype I] :
    mass s.top.ker ≤ ∑ i, mass (P.original.Factor i) := by
  rw [mass.congr s.kernelEquiv]
  exact s.links.product_mass

end GI.Height.Alignment.Schedule
