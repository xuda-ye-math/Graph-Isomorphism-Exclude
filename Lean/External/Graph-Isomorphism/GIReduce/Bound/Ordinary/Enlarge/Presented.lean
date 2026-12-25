module

public import GITheory.Bound.Enlarge.Minimal
public import GIReduce.Bound.Ordinary.Diagonal.Detect
public import GITheory.Group.Services.Search.Piece

@[expose] public section

/-!
# Presenting the independently enlarged group

The original cover and top have numbered actions. All operations
use generator lists, the explicit row partition, and permutation
sifting. The class bound is only on the projection and top.
-/

namespace GI.Faithful.Linked

structure Presented (d m s k n : ℕ) (G Q : Type) [Group G] [Group Q] where
  projection : Projection G Q (Fin k) (Fin n)
  cover : G →* Perm m
  faithful : Function.Injective cover
  generators : List G
  generated : listGroup generators = ⊤
  numbered : Numbered d s Q
  bounded : GammaHat d projection.points.range

namespace Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

abbrev P := x.projection

def input : Input d m s k n G Q where
  system := x.P.original
  source _ := false
  target _ := false
  cover := x.cover
  faithful := x.faithful
  generators := x.generators
  generated := x.generated
  numbered := x.numbered
  onto := x.P.onto
  incidence i y := decide (x.P.owner y = i)
  incidence_eq _ _ := decide_eq_true_iff

abbrev labels := x.input.labeling

theorem label_iff (i j : Fin k) :
    x.labels.label i = x.labels.label j ↔ x.P.original.rowKernel i = x.P.original.rowKernel j :=
  x.input.S.first_iff _ x.input.detects i j

def grouped : Presented d m s k n G Q where
  projection := x.P.coarsen x.labels
  cover := x.cover
  faithful := x.faithful
  generators := x.generators
  generated := x.generated
  numbered := x.numbered
  bounded := x.bounded

def roots : List x.P.top.ker := Service.fullList _ _ x.input.kernel_eq

theorem roots_eq : listGroup x.roots = ⊤ := Service.fullList_eq _ _ _

def partList (i : Fin k) := x.roots.map (x.P.embedAt i)

theorem partList_eq (i : Fin k) : listGroup (x.partList i) = (x.P.embedAt i).range := by
  rw [partList,listGroup_map,x.roots_eq,Subgroup.map_top]

def pieces := (List.finRange k).flatMap x.partList

def lifts := x.generators.map x.P.lift

def complete := x.pieces ++ x.lifts

def localRelations (i : Fin k) := (x.input.support i).map x.P.lift

theorem localRelations_eq (i : Fin k) :
    listGroup (x.localRelations i) = (x.P.original.supported i).map x.P.lift := by
  rw [localRelations,listGroup_map,x.input.support_eq]
  rfl

def relations := (List.finRange k).flatMap x.localRelations

end Presented
end GI.Faithful.Linked
