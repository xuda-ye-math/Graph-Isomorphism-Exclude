module

public import Isomorphism.First.Enumeration.Mixed.Selection.Orbit

@[expose] public section

/-!
# One hierarchy starting at the ordered orbit of a chosen center
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

namespace World

variable (u : World) (x : u.B.X)

abbrev length := (u.groupRow x).points.length

def bottom : u.Level where
  n := u.length x
  action := (u.groupRow x).action
  names :=
    { cell := fun j => {(u.groupRow x).atRow j}
      moves := fun j g => by rw [(u.groupRow x).equivariant,Subset.act_singleton] }
  positive := List.length_pos_of_mem (Tables.Roster.center _ _ _ _)
  transitive := Tables.Roster.transitive _ _ _ _
  bounded := Tables.Roster.orbit_size _ _ _ _

theorem slot_eq (j : Fin u.B.n) :
    bit (j.val = (u.B.rank x).val) = bit (u.B.slot j ∈ ({x} : Finset u.B.X)) := by
  rw [Finset.mem_singleton,Fin.val_inj,← u.B.rank.injective.eq_iff (a := u.B.slot _),u.position]

end World

variable {α : Type} {Γ : Context α} {u : α → World} {x : ∀ i, (u i).B.X}

namespace Input

variable (h : Input Γ u) (hx : Point Γ u x)
include h hx

theorem induced (g : ∀ i, (u i).G) (hg : Scan.Table Γ (fun i => (u i).perm (g i))) :
    Scan.Table Γ (fun i => ((u i).groupRow (x i)).action.toPerm (g i)) := by
  let r := fun i => (u i).groupRow (x i)
  let n := fun i => (u i).length (x i)
  let m := fun z : Σ i, Fin (n i) => n z.1
  let t := fun z : Σ i, Fin (n i) => (r z.1).action.toPerm (g z.1) z.2
  let k := fun z : Σ i, Fin (n i) =>
    ((u z.1).perm (g z.1) ((u z.1).B.rank ((r z.1).atRow z.2))).val
  have a := h.orbit hx
  have b : Num (Γ.bindFin n) k := (hg.liftFin n).apply
    (j := fun z => (u z.1).B.rank ((r z.1).atRow z.2)) a.all
  let P := fun (z : Σ i, Fin (n i)) (j : Fin (m z)) =>
    ((u z.1).B.rank ((r z.1).atRow j)).val = k z
  have hit (z : Σ i, Fin (n i)) : P z (t z) :=
    congrArg Fin.val ((u z.1).permute (x z.1) (g z.1) z.2)
  apply Scan.table a.count
  apply firstFin (Γ := Γ.bindFin n) (p := P) (a.count.liftFin n)
    (bit_eq_num (a.liftFin n).all (b.liftFin m)) t hit
  intro z j lt eq
  exact lt.ne (congrArg Fin.val ((r z.1).injective
    ((u z.1).B.rank.injective (Fin.ext (eq.trans (hit z).symm)))))

theorem names :
    Sheet Γ (fun i => (u i).B) (n := fun i => (u i).length (x i))
      (fun i j => {((u i).groupRow (x i)).atRow j}) := by
  let n := fun i => (u i).length (x i)
  let m := fun z : Σ i, Fin (n i) => (u z.1).B.n
  have a := h.orbit hx
  apply Sheet.make a.count
  · apply Shown.make (h.degree.liftFin n)
    apply (bit_eq_num (Num.finIndex (Γ.bindFin n) m) (a.all.liftFin m)).congr
    intro z
    exact (u z.1.1).slot_eq (((u z.1.1).groupRow (x z.1.1)).atRow z.1.2) z.2

theorem images :
    PermList Γ (fun i => (u i).gens.map ((u i).groupRow (x i)).action.toPerm) := by
  let k := fun i => (u i).gens.length
  have y : Point (Γ.bindFin k) (u ∘ Sigma.fst) (fun z => x z.1) := Num.liftFin hx k
  have g := Atom.Probe.entries (l := fun i => (u i).gens)
    (f := fun i => (u i).perm) h.columns h.degree
  have q := induced (Γ := Γ.bindFin k) (u := u ∘ Sigma.fst)
    (x := fun z => x z.1) (h.liftFin k) y (fun z => (u z.1).gens.get z.2) g
  exact Atom.Probe.mapTables (l := fun i => (u i).gens)
    (fun i => ((u i).groupRow (x i)).action.toPerm) h.generators q

theorem leaves : View Γ (u := u) (fun i => (u i).bottom (x i)) :=
  ⟨h.names hx,h.images hx⟩

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
