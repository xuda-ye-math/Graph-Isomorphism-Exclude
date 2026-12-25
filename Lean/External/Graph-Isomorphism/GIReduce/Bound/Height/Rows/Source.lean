module

public import GIReduce.Bound.Height.Rows.Numbering
public import GIReduce.Bound.Intersection.Numbered
public import GITheory.Group.Services.Search.Piece
public import GITheory.Bound.Rows.Descend

@[expose] public section

/-!
# The aligned top and its kernel

Start with generators of a subgroup of the original cover, typically the
full preimage of an aligned upper answer. Sift the kernel of the restricted
top action and retain a lift of each element of its actual image. No
hypothesis on the composition factors of the cover is used.
-/

namespace GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j : Internal d} (F : Frame j)

structure RowSource where
  generators : List j.cover.group
  exactTop : F.top.ker = F.kernel

namespace RowSource

variable {F} (x : F.RowSource)

abbrev D := listGroup x.generators

abbrev Q := x.D.map F.top

abbrev top : x.D →* x.Q := F.top.subgroupMap x.D

abbrev S := x.top.ker

theorem onto : Function.Surjective x.top := F.top.subgroupMap_surjective x.D

theorem kernel_iff (g : x.D) : g ∈ x.S ↔ g.val ∈ F.kernel := by
  rw [← x.exactTop,MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

def cover := j.cover.group.subtype.comp x.D.subtype

theorem faithful : Function.Injective x.cover :=
  j.cover.group.subtype_injective.comp x.D.subtype_injective

def roots := Service.fullList x.D x.generators rfl

theorem roots_eq : listGroup x.roots = ⊤ := Service.fullList_eq _ _ _

theorem roots_length : x.roots.length = x.generators.length := by
  rw [roots,Service.fullList,Service.liftList_length]

def lifts : Lifts x.top (listGroup x.roots) :=
  Lifts.compute x.cover x.Q.subtype x.faithful x.Q.subtype_injective x.top x.roots

def pick := x.lifts.pick

theorem pick_top (q : x.Q) : x.top (x.pick q) = q := by
  apply x.lifts.maps
  rw [x.roots_eq,Subgroup.map_top_of_surjective _ x.onto]
  exact Subgroup.mem_top _

def kernelList := x.lifts.kernel

theorem kernel_eq : listGroup x.kernelList = x.S := by
  rw [kernelList,x.lifts.kernel_eq,x.roots_eq,top_inf_eq]

theorem kernel_length :
    x.kernelList.length ≤ x.generators.length + (F.degree+j.degree)*(j.degree+F.degree) := by
  rw [← x.roots_length]
  exact Lifts.kernelList_length _ _ x.faithful _ _

include x in
theorem top_class : GammaHat d F.top.range := by
  have hk : j.cover.denominator ≤ F.top.rangeRestrict.ker := by
    intro g hg
    exact Subtype.ext (MonoidHom.mem_ker.mp (x.exactTop.ge (F.full hg)))
  apply GammaHat.of_surjective (j.cover.descend F.top.rangeRestrict hk) _ j.classBound
  intro y
  obtain ⟨g,hg⟩ := F.top.rangeRestrict_surjective y
  exact ⟨j.cover.project g,hg⟩

theorem subgroup : x.Q ≤ F.top.range := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨g,rfl⟩

def numbered : Numbered d F.degree x.Q where
  action := x.Q.subtype
  injective := x.Q.subtype_injective
  gens := x.roots.map x.top
  generated := by rw [listGroup_map,x.roots_eq,Subgroup.map_top_of_surjective _ x.onto]
  classBound := GammaHat.of_injective (Subgroup.inclusion x.subgroup)
    (Subgroup.inclusion_injective _) x.top_class

theorem numbered_length : x.numbered.gens.length = x.generators.length := by
  rw [numbered,List.length_map,x.roots_length]

theorem top_order : Nat.clog 2 (Nat.card x.Q) ≤ F.topLog := by
  apply Nat.clog_mono_right
  apply (Subgroup.card_le_of_le x.subgroup).trans
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange F.top).symm.toEquiv).le.trans
    (by rw [x.exactTop])

end RowSource
end GI.Faithful.Ordinary.Frame
