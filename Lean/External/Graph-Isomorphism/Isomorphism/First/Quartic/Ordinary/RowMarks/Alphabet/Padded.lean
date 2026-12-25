module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Catalogue
public import GIMachine.First.Atom.Pointwise.Columns

@[expose] public section

/-!
# A faithful presentation with room for the original generator list

Recognition on the exposed target uses its own generator order. Extend
the action by one fixed point per generator, so the length condition on
a presentation holds without changing that order.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Service
open GI.Faithful

variable (x : Catalogue)

abbrev fixed : RightAction x.v.G (Fin x.s.length) :=
  RightAction.ofPerm (1 : x.v.G →* Perm x.s.length)

abbrev padded := Atom.Pointwise.joined x.v x.fixed (Equiv.refl _)

def padDomain : Domain x.v.G (Fin (x.v.n + x.s.length)) where
  ρ := RightAction.ofPerm x.padded.act
  faithful := by rw [RightAction.toPerm_ofPerm]; exact x.padded.faithful
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

theorem pad_act : x.padDomain.ρ.toPerm = x.padded.act :=
  RightAction.toPerm_ofPerm _

theorem pad_left (g : x.v.G) (i : Fin x.v.n) :
    x.padDomain.ρ.toPerm g (Fin.castAdd x.s.length i) =
      Fin.castAdd x.s.length (x.v.act g i) := by
  rw [pad_act]
  exact Atom.Pointwise.left_action _ _ _ _ _

theorem pad_right (g : x.v.G) (i : Fin x.s.length) :
    x.padDomain.ρ.toPerm g (Fin.natAdd x.v.n i) = Fin.natAdd x.v.n i := by
  rw [pad_act,Atom.Pointwise.right_action,fixed,RightAction.toPerm_ofPerm]
  rfl

variable {α : Type} {Γ : Formula.Context α} {x : α → Catalogue}

namespace Data

variable (h : Data Γ x)
include h

theorem gen_count : Num Γ (fun i => (x i).s.length) :=
  h.gens.count.congr (fun _ => List.length_map _)

theorem pad {g : ∀ i, (x i).v.G} (hg : Scan.Table Γ (fun i => (x i).v.act (g i))) :
    Scan.Table Γ (fun i => (x i).padDomain.ρ.toPerm (g i)) :=
  Atom.Pointwise.join_table h.length h.gen_count hg (Scan.Table.identity h.gen_count)
    (fun i => (x i).pad_left (g i)) (fun i => (x i).pad_right (g i))

theorem padded_list :
    PermList Γ (fun i => (x i).s.map (x i).padDomain.ρ.toPerm) := by
  let n := fun i => (x i).s.length
  apply Atom.Probe.mapTables (l := fun i => (x i).s)
    (fun i => (x i).padDomain.ρ.toPerm) h.gen_count
  exact (h.liftFin n).pad (g := fun z => (x z.1).s.get z.2)
    (Atom.Probe.entries (l := fun i => (x i).s) (f := fun i => (x i).v.act) h.gens h.length)

end Data
end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue
