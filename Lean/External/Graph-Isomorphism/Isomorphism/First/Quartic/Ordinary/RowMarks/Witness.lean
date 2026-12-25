module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Access
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# Restricting the simple projections to a common witness

The axes of different slots live over different local groups. Restrict
every axis to the same normal subgroup of the cover, namely the total
witness. The restricted maps are still surjective by isolation. Their
kernels distinguish the axes.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Service
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine.Height

variable {d : ℕ} {j : Internal d} (F : Frame j)

abbrev total : Atom.View where
  G := F.Total
  X := Fin j.degree
  D := j.base.domain.restrict F.Total
  n := j.degree
  e := Equiv.refl _
  order := by
    change (List.finRange j.degree).map id = _
    rw [List.map_id]

theorem total_act (g : F.Total) : (total F).act g = g.val.val := by
  change (Equiv.refl _).permCongrHom
    ((RightAction.ofPerm (j.cover.group.subtype.comp F.Total.subtype)).toPerm g) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

def generators : List F.Total :=
  fullList F.Total F.witnessSlice.gens F.witnessSlice.generated

theorem generated : listGroup (generators F) = ⊤ :=
  fullList_eq _ _ _

theorem generator_map :
    (generators F).map (total F).act = F.witnessSlice.gens.map j.cover.group.subtype := by
  have h : (generators F).map F.Total.subtype = F.witnessSlice.gens :=
    liftList_map F.Total F.witnessSlice.gens F.witnessSlice.generated.le
  refine Eq.trans ?_ (congrArg (List.map j.cover.group.subtype) h)
  rw [List.map_map]
  exact List.map_congr_left (fun g _ => total_act F g)

def simple (a : F.Axis) : MapAt (total F) where
  T := F.Atom a
  simple := inferInstance
  perfect := inferInstance
  X := ((F.factors a.1).item a.2).X
  degree := ((F.factors a.1).item a.2).degree
  domain := ((F.factors a.1).item a.2).domain
  p := F.axisMap a
  onto := F.axis_onto a

def testList (a : F.Axis) : List F.Total :=
  (simple F a).kernel (total F).D (generators F)

theorem testList_eq (a : F.Axis) :
    listGroup (testList F a) = (F.axisMap a).ker :=
  (simple F a).kernel_eq (total F).D (generators F) (generated F)

theorem localized (a : F.Axis) (g : F.Total) :
    (domain (query F a.1)).act (F.localize a.1 g) = (total F).act g := by
  exact (applies F (F.fromTotal g)).trans (total_act F g).symm

theorem axis_eval (a : F.Axis) (g : F.Total) :
    action ((F.factors a.1).item a.2) (F.localize a.1 g) = action (simple F a) g := rfl

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
