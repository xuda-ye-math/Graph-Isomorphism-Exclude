module

public import GIReduce.Bound.Height.Parts
public import GIReduce.Bound.Ordinary.Product

@[expose] public section

/-!
# Local residuals of an ordinary frame

Modulo the denominator the difference between k and its i-th lift
is precisely k with the i-th component erased. These differences
on the kernel generators, together with the original denominator,
give the full kernel of the i-th local projection.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Service GI.Height.Compute Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j) (i : Fin F.m)

abbrev localMap := (F.factor i).rangeRestrict

theorem localOnto : Surjective (F.localMap i) := (F.factor i).rangeRestrict_surjective

def heightDomain := (domain j.cover).restrict F.kernel

def rels :=
  (fullList j.cover.denominator j.cover.relations j.cover.denominator_generated).map
    (inclusion F.full)

theorem rels_eq : listGroup F.rels = F.components.ker := by
  rw [rels,listGroup_map,fullList_eq,Subgroup.map_top,inclusion_range,← F.ker_eq,
    project]
  exact congrArg (fun K => K.subgroupOf F.kernel) j.cover.ker_project.symm

def omitMap : F.kernel →* F.Parts :=
  MonoidHom.pi fun a => if i = a then 1 else F.localMap a

def remainder (x : F.kernel) := x * (F.lift i x)⁻¹

theorem omit_eq (x : F.kernel) : F.components (F.remainder i x) = F.omitMap i x := by
  funext a
  change F.localMap a (x * (F.lift i x)⁻¹) = (if i = a then (1 : F.kernel →* F.Part a)
    else F.localMap a) x
  by_cases he : i = a
  · subst a
    rw [ite_eq_left rfl,MonoidHom.one_apply]
    apply Subtype.ext
    change F.factor i _ = 1
    rw [map_mul,map_inv,F.same,mul_inv_cancel]
  rw [ite_eq_right he]
  apply Subtype.ext
  change F.factor a _ = F.factor a x
  rw [map_mul,map_inv,F.different i a he,inv_one,mul_one]

theorem omitted (x : F.kernel) : F.components x ∈ (F.omitMap i).range ↔ x ∈ (F.localMap i).ker := by
  constructor
  · rintro ⟨y,hy⟩
    rw [MonoidHom.mem_ker]
    change F.components x i = 1
    rw [← hy]
    change (if i = i then (1 : F.kernel →* F.Part i) else F.localMap i) y = 1
    rw [ite_eq_left rfl,MonoidHom.one_apply]
  intro hx
  refine ⟨x,?_⟩
  funext a
  change (if i = a then (1 : F.kernel →* F.Part a) else F.localMap a) x = F.localMap a x
  split
  · subst a
    exact (MonoidHom.mem_ker.mp hx).symm
  rfl

def localKernel :=
  F.heightDomain.reduce (F.roots.map (F.remainder i) ++ F.rels)

theorem localKernel_eq : listGroup (F.localKernel i) = (F.localMap i).ker := by
  have he : (F.roots.map (F.remainder i)).map F.components = F.roots.map (F.omitMap i) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => F.omit_eq i x
  rw [localKernel,Domain.reduce_eq,listGroup_append,F.rels_eq,← comap_map_eq,← listGroup_map,
    he,listGroup_map,F.roots_generated,Subgroup.map_top]
  exact Subgroup.ext fun x => F.omitted i x

theorem localKernel_length : (F.localKernel i).length ≤ j.degree ^ 2 := by
  simpa only [localKernel,Fintype.card_fin] using F.heightDomain.reduce_bound
    (F.roots.map (F.remainder i) ++ F.rels)

noncomputable def filtration :=
  compute F.heightDomain F.roots F.roots_generated (F.localMap i) (F.localOnto i)
    (F.localKernel i) (F.localKernel_eq i)

theorem filtration_eq (k : ℕ) :
    listGroup ((F.filtration i).level k).gens =
      (GI.Height.residual k (F.Part i)).comap (F.localMap i) := (F.filtration i).generators _

theorem filtration_height : (F.filtration i).levels = GI.Height.height (F.Part i) :=
  (F.filtration i).exact_height

noncomputable def localPart (b : Option Bool) :=
  (F.filtration i).partList F.heightDomain (F.localKernel i) (F.localKernel_eq i) b

theorem localPart_eq (b : Option Bool) :
    listGroup (F.localPart i b) = (GI.Height.part (F.Part i) b).comap (F.localMap i) :=
  (F.filtration i).part_eq (F.localOnto i) _ _ _ b

theorem localPart_length (b : Option Bool) : (F.localPart i b).length ≤ j.degree ^ 2 := by
  simpa only [localPart,Fintype.card_fin] using (F.filtration i).part_length F.heightDomain
    (F.localKernel i) (F.localKernel_eq i) b

end GI.Faithful.Ordinary.Frame

