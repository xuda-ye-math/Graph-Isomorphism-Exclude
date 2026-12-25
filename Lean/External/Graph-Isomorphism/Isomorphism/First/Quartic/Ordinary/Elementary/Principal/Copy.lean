module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Carrier
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Points
public import GIMachine.First.Joint.Lift.Ambient

@[expose] public section

/-!
# Evaluating a synchronized permutation

A right action is recorded as a permutation using the inverse group
element. Computing the inverse permutation first lets us use the row
of the source label itself. The final inversion restores the convention
of the physical table.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Source

variable (s : Source)

abbrev quotient := s.task.orbitProjection s.x.F
abbrev chart := s.task.principalChart s.x.F s.q.inside s.active
abbrev Sync := s.quotient.synchronized s.N.action
abbrev Cover := s.task.PrincipalCover s.x.F s.q.inside s.active
abbrev Top := (s.task.top s.x.F).range
abbrev outer := s.quotient.outer s.N.action
abbrev row := s.quotient.row s.N.action
abbrev letter := s.quotient.labels s.N.action
abbrev labels := labelsAction s.N s.gamma
abbrev copied := s.D.copied s.quotient (GI.Vector.Affine.semisimple_normal s.task.leaf.simple _)
abbrev blocks := s.scan.blocks (m := s.x.F.degree) s.roster
  (s.task.typeList_nodup s.x.F) (s.task.typeList_full s.x.F)

def copy := s.place.permCongrHom.toMonoidHom.comp s.copied.toPerm

variable (z : s.Sync) (i : s.Position)

theorem copy_forward :
    s.place.symm (s.copy z⁻¹ i) = s.copied.act (s.place.symm i) z := by
  change s.place.symm (s.place (s.copied.toPerm z⁻¹ (s.place.symm i))) = _
  rw [Equiv.symm_apply_apply,RightAction.toPerm_apply,inv_inv]

theorem row_letter (a : s.Label) :
    s.letter.act a (s.outer z) = s.labels.act a (s.row z a) :=
  (s.quotient.row_label s.N.action z a).symm

theorem copy_tag : s.tag (s.copy z⁻¹ i) =
    s.number (s.labels.act (s.roster.get (s.tag i)) (s.row z (s.roster.get (s.tag i)))) := by
  rw [tag,place_get,copy_forward,tag,place_get,s.at_number]
  apply congrArg s.number
  rw [copied,GI.Abelian.Types.Layer.LocalPoints.copy_label]
  rw [← row_letter]

theorem copy_old : s.old (s.copy z⁻¹ i) =
    (s.point (s.row z (s.roster.get (s.tag i))))⁻¹ (s.old i) := by
  rw [old,place_get,copy_forward,tag,place_get,s.at_number,old,place_get]
  rfl

theorem chart_left (j : Fin s.x.F.degree) :
    s.chart.map z (Fin.castAdd s.carriers.length j) =
    Fin.castAdd s.carriers.length ((s.outer z).val j) := by
  let R := s.D.parallel s.quotient (GI.Vector.Affine.semisimple_normal s.task.leaf.simple _)
    (s.task.top s.x.F).range.subtype
  have h (j : Fin s.x.F.degree) : s.blocks (.inl j) = Fin.castAdd s.carriers.length j := rfl
  rw [← h,← h]
  change s.blocks.permCongr (R.toPerm z) (s.blocks (.inl j)) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,RightAction.toPerm_apply]
  apply congrArg s.blocks
  change Sum.inl ((((s.task.top s.x.F).range.subtype.comp s.outer) z⁻¹)⁻¹ j) = _
  rw [map_inv,inv_inv]
  rfl

theorem chart_right : s.chart.map z (Fin.natAdd s.x.F.degree i) =
    Fin.natAdd s.x.F.degree (s.copy z i) := by
  let R := s.D.parallel s.quotient (GI.Vector.Affine.semisimple_normal s.task.leaf.simple _)
    (s.task.top s.x.F).range.subtype
  have h (j : s.Carrier) : s.blocks (.inr j) = Fin.natAdd s.x.F.degree (s.place j) := rfl
  obtain ⟨y,rfl⟩ := s.place.surjective i
  change s.chart.map z (Fin.natAdd s.x.F.degree (s.place y)) =
    Fin.natAdd s.x.F.degree (s.place (s.copied.toPerm z (s.place.symm (s.place y))))
  rw [Equiv.symm_apply_apply,← h,← h]
  change s.blocks.permCongr (R.toPerm z) (s.blocks (.inr y)) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

end Source


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
