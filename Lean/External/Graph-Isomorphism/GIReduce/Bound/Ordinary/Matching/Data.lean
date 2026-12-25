module

public import GIReduce.Bound.Intersection.Numbered
public import GITheory.Group.Services.Search.Piece
public import GITheory.Bound.Rows.Descend

@[expose] public section

/-!
# Kernel lists for a projected binary matching problem

The cover action is arbitrary. Only the image used as the top group
of the compatible table must belong to the composition class.
-/

namespace GI.Faithful.Ordinary.Matching

structure Problem (d m s n : ℕ) (G : Type) [Group G] where
  cover : G →* Perm m
  faithful : Function.Injective cover
  top : G →* Perm s
  bounded : GammaHat d top.range
  coset : GeneratorCoset G
  action : RightAction G (Fin n)
  source : Fin n → Bool
  target : Fin n → Bool

namespace Problem

variable {G : Type} [Group G] {d m s n : ℕ} (x : Problem d m s n G)

abbrev L := listGroup x.coset.generators
abbrev Q := x.L.map x.top
abbrev projection : x.L →* x.Q := x.top.subgroupMap x.L

def lift : Lifts x.top x.L :=
  Lifts.compute x.cover (MonoidHom.id _) x.faithful (fun _ _ e => e)
    x.top x.coset.generators

def pick (y : x.Q) : x.L := ⟨x.lift.pick y, x.lift.inside _ y.property⟩

theorem pick_spec (y : x.Q) : x.projection (x.pick y) = y :=
  Subtype.ext (x.lift.maps _ y.property)

theorem subgroup : x.Q ≤ x.top.range := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨g,rfl⟩

def numbered : Numbered d s x.Q where
  action := x.Q.subtype
  injective := x.Q.subtype_injective
  gens := Service.fullList x.Q (x.coset.generators.map x.top) (listGroup_map _ _)
  generated := Service.fullList_eq _ _ _
  classBound := GammaHat.of_injective (Subgroup.inclusion x.subgroup)
    (Subgroup.inclusion_injective _) x.bounded

theorem gens_length : x.numbered.gens.length = x.coset.generators.length := by
  simp only [numbered,Service.fullList,Service.liftList_length,List.length_map]

def kernelList : List x.L :=
  Service.liftList x.L x.lift.kernel (x.lift.kernel_eq.le.trans inf_le_left)

theorem kernel_eq : listGroup x.kernelList = x.projection.ker := by
  rw [kernelList,Service.liftList_eq,x.lift.kernel_eq]
  ext g
  change (g.val ∈ x.L ∧ x.top g.val = 1) ↔ x.projection g = 1
  exact ⟨fun h => Subtype.ext h.2,fun h => ⟨g.property,congrArg Subtype.val h⟩⟩

theorem kernel_length :
    x.kernelList.length ≤ x.coset.generators.length + (s+m)*(m+s) := by
  rw [kernelList,Service.liftList_length]
  exact Lifts.kernelList_length _ _ x.faithful _ _

end Problem
end GI.Faithful.Ordinary.Matching
