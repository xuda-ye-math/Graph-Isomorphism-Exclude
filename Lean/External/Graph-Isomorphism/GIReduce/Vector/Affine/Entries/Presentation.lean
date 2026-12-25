module

public import GIReduce.Vector.Affine.Entries.Number
public import GIReduce.Vector.Affine.Entries.Small

@[expose] public section

/-!
# Constructive recognition of the large local factor

The three-cycle routine runs on the lifted factor in the original
permutation cover. Equality in the factor is computed by a membership
test for the silent denominator.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Recognition

variable (i : w.Index)

def projection : w.lift i →* w.image i :=
  (w.q.comp (w.lift i).subtype).codRestrict _ fun g => g.property

theorem projection_onto : Function.Surjective (w.projection i) := by
  rintro ⟨t,ht⟩
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective w.B t
  exact ⟨⟨g,show w.q g ∈ w.image i from hg.symm ▸ ht⟩,Subtype.ext hg⟩

def lowList := (asMembers w.B w.lower.gens w.lower.generated).map (inclusion (w.lower_le i))

theorem lowList_eq : listGroup (w.lowList i) = (w.projection i).ker := by
  rw [lowList,listGroup_map,asMembers_generated,Subgroup.map_top,inclusion_range]
  ext g
  change g.val ∈ w.B ↔ w.projection i g = 1
  have he : g.val ∈ w.B ↔ w.q g.val = 1 := by
    rw [← MonoidHom.mem_ker,show w.q.ker = w.B from QuotientGroup.ker_mk' _]
  rw [he]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

variable [DecidableEq P]

def liftedGenerators := asMembers (w.lift i) (w.factorGens i) (w.factorGens_eq i)

theorem liftedGenerators_eq : listGroup (w.liftedGenerators i) = ⊤ := asMembers_generated _ _ _

def imageGenerators := (w.liftedGenerators i).map (w.projection i)

theorem imageGenerators_eq : listGroup (w.imageGenerators i) = ⊤ := by
  rw [imageGenerators,listGroup_map,w.liftedGenerators_eq,
    Subgroup.map_top_of_surjective _ (w.projection_onto i)]

def enumerate : w.image i ≃ Fin (w.order i) :=
  letI := w.imageEq i
  Numbering.number (w.imageGenerators i) _ (w.imageGenerators_eq i) (w.exact_order i).symm

def presentation (h : w.Large i) : Presentation (Fintype.card P) d (w.lift i) (w.image i) where
  domain := N.numberedDomain.restrict _
  project := w.projection i
  onto := w.projection_onto i
  gens := w.liftedGenerators i
  generated := w.liftedGenerators_eq i
  short := by
    simpa only [liftedGenerators,asMembers,List.length_map,List.length_attach] using w.factorGens_length i
  low := w.lowList i
  kernel := w.lowList_eq i
  short_low := by
    simpa only [lowList,asMembers,List.length_map,List.length_attach] using w.lower.short
  order := w.order i
  exact_order := w.exact_order i
  model := h

structure Natural where
  n : ℕ
  large : 9 ≤ n
  bounded : n ≤ d
  model : w.image i ≃* alternatingGroup (Fin n)
  count : ℕ
  short : count ≤ listingBound d (Fintype.card P)

def recognize (h : w.Large i) : w.Natural i :=
  letI := w.imageEq i
  let y := w.presentation i h
  let r := y.search
  let t := y.sample r.hit
  ⟨_,t.size.1,t.size.2,t.recognize,r.listed,r.bound⟩

end GI.Vector.Affine.Job.Seed
