module

public import GIMachine.First.Atom.Exposure.Stop

@[expose] public section

/-!
# The original point order on singleton orbits

Each orbit has its original point as a canonical label. This
labelling preserves the generator action and the exact order of
the points after quotient formation.
-/

namespace GI.RAM.First.Atom.Exposure.Data

open GI.Service

variable (u : Data)

def labels : Quotient u.partition.r ≃ Fin u.n where
  toFun := Quotient.lift id (fun _ _ h => (u.related _ _).mp h)
  invFun := Quotient.mk _
  left_inv q := Quotient.inductionOn q (fun _ => rfl)
  right_inv _ := rfl

theorem labels_mk (x : Fin u.n) : u.labels (Quotient.mk _ x) = x := rfl

theorem ordered : u.partition.points.map u.labels = List.finRange u.n := by
  have hi : Function.Injective (Quotient.mk u.partition.r) :=
    fun x y h => (u.related x y).mp (Quotient.exact h)
  rw [Partition.points,List.dedup_eq_self.mpr (u.D.nodup.map hi),List.map_map]
  exact (List.map_id u.D.points).trans u.order

def view : View where
  G := u.model.A
  X := u.model.X
  D := u.model.domain
  n := u.n
  e := u.labels
  order := u.ordered

instance nontrivialView : Nontrivial u.view.G := u.model.nontrivial

abbrev project : u.G →* u.view.G := u.partition.action.toPerm.rangeRestrict

theorem visible (g : u.G) : u.view.act (u.project g) = u.D.ρ.toPerm g := by
  apply Equiv.ext
  intro x
  have h := u.view.agrees (u.project g) (Quotient.mk u.partition.r x)
  change u.view.act (u.project g) x =
    u.labels ((RightAction.ofPerm u.partition.action.toPerm.range.subtype).toPerm
      (u.project g) (Quotient.mk u.partition.r x)) at h
  rw [RightAction.toPerm_ofPerm] at h
  exact h

theorem lift_visible (a : u.model.A) :
    u.D.ρ.toPerm (u.model.lift a) = u.view.act a := by
  have he : u.project (u.model.lift a) = a :=
    u.D.lift_eq u.partition.imageDomain u.project u.s u.generated
      u.partition.action.toPerm.rangeRestrict_surjective a
  rw [← u.visible,he]

theorem generators :
    u.model.gens.map u.view.act = compressGenerators (u.s.map u.D.ρ.toPerm) := by
  change ((u.D.reduce u.s).map u.project).map u.view.act = _
  rw [List.map_map]
  have hv : u.view.act ∘ u.project = u.D.ρ.toPerm := funext u.visible
  rw [hv]
  exact (Window.compress_map u.D.ρ.toPerm u.D.faithful u.D.member_iff groupMember_spec u.s).symm

theorem result :
    u.D.ρ.toPerm (u.D.atom u.s u.generated u.φ u.onto u.t u.denominator).val =
      u.view.act (u.view.D.faithfulAtom u.model.gens u.model.generated).val := by
  rw [Domain.atom,u.stops]
  exact u.lift_visible _

end GI.RAM.First.Atom.Exposure.Data
