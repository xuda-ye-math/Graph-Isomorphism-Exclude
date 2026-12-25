module

public import Isomorphism.LogSquared.LinearRAM.Tables
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Order
public import Isomorphism.First.Quartic.Ordinary.Elementary.Words
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Request

@[expose] public section

/-!
# The raw leaf used by a principal or perfect residual program

This specialization of the elementary controller uses only the current
stage and the ordered affine item. The parent is represented by its
measure, with no reference to an earlier timing function.
-/

noncomputable section


namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)

structure Source where
  x : StageInput
  q : Item x.F x.hd
  point_order : q.task.Ordered
  active : ¬ q.task.topOnly x.F

namespace Source

variable (s : Source)

abbrev task := s.q.task
abbrev M := s.task.entry.frame
abbrev N := s.task.leaf.frame

theorem nodup : s.N.points.Nodup := by
  rw [show s.N.points = (s.x.j.single s.x.hd).pairDomain.points from s.point_order]
  exact (s.x.j.single s.x.hd).pairDomain.nodup

def view : Affine.Descent.View s.N (Jobs.cover s.N) :=
  Layers.Affine.Build.view s.N s.nodup

def original : Affine.Descent.View s.M (Jobs.cover s.M) :=
  Layers.Affine.Build.view s.M (s.x.j.single s.x.hd).pairDomain.nodup

theorem generators : s.N.gens ≠ [] := by
  intro he
  apply s.active
  apply (s.task.topOnly_iff s.x.F).mpr
  intro g _
  have hg : g ∈ listGroup s.N.gens := s.N.generated.symm ▸ Subgroup.mem_top g
  rw [he] at hg
  have one : g = 1 := by simpa [listGroup] using hg
  subst g
  exact s.N.action.act_one

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
