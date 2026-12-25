module

public import GIReduce.Bound.Height.Rows.Supplement

@[expose] public section

/-!
# An aligned generating list defines a side of the displayed problem

Agreement modulo the witness implies surjectivity onto the top. The
input list can be kept as it is, with membership certificates attached.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Service Subgroup

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource) (b : Bool)
    (a : List j.cover.group) (ha : listGroup a ≤ x.D)
    (hp : x.D ≤ listGroup a ⊔ F.Total)

include ha hp in
theorem side_onto : Function.Surjective (x.top.comp ((listGroup a).subgroupOf x.D).subtype) := by
  intro q
  obtain ⟨g,rfl⟩ := x.onto q
  obtain ⟨u,hu,v,hv,he⟩ := mem_sup_of_normal_right.mp (hp g.property)
  refine ⟨⟨⟨u,ha hu⟩,hu⟩,Subtype.ext ?_⟩
  change F.top u = F.top g.val
  have h : F.top v = 1 := MonoidHom.mem_ker.mp (x.exactTop.ge (F.witnessSlice_le hv))
  rw [← he,map_mul,h,mul_one]

def side (ha : listGroup a ≤ x.D) (hp : x.D ≤ listGroup a ⊔ F.Total) :
    (x.presented b).Side where
  group := (listGroup a).subgroupOf x.D
  generators := liftList x.D a ha
  generated := liftList_eq _ _ _
  onto := x.side_onto a ha hp

theorem side_group : (x.side b a ha hp).group.map x.D.subtype = listGroup a :=
  map_subgroupOf_eq_of_le ha

theorem side_length : (x.side b a ha hp).generators.length = a.length :=
  liftList_length _ _ ha

theorem side_aligned : x.Aligned b (x.side b a ha hp) := by
  rw [Aligned,x.side_group b a ha hp]
  exact hp

end GI.Faithful.Ordinary.Frame.RowSource
