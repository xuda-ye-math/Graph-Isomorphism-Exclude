module

public import Isomorphism.First.Quartic.Ordinary.RowMatch.Orbits

@[expose] public section

/-!
# The quotient action on kernel orbits

A computed lift gives the action on points. Descent through the
parent table turns it into a permutation of the orbits. The result
is independent of the selected lift.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus.Match

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.RAM.ShortRead

variable {α : Type} {Γ : Context α} {d m s n : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)]
    {x : ∀ a, Matching.Problem (d a) (m a) (s a) (n a) (G a)}

section

variable {G : Type} [Group G] {d m s n : ℕ} (x : Matching.Problem d m s n G)

theorem agrees (q : x.Q) (i : Fin n) :
    x.layer.layer.parent (x.restricted.toPerm (x.pick q) i) =
      x.induced.toPerm q (x.layer.layer.parent i) := by
  rw [RightAction.toPerm_apply,RightAction.toPerm_apply,x.layer.layer.respects]
  have e := GI.Faithful.Rows.down_act x.projection x.pick x.pick_spec x.layer
    (x.layer.layer.parent i) (x.pick q)⁻¹
  rw [map_inv,x.pick_spec] at e
  exact e.symm

end

namespace Known

variable (h : Known Γ x)
include h

theorem pick (q : ∀ a, (x a).Q)
    (hq : Scan.Table Γ (fun a => (x a).numbered.action (q a))) :
    Scan.Table Γ (fun a => (x a).cover ((x a).pick (q a)).val) :=
  Affine.TopOnly.Columns.pick (fun a => (x a).cover) (fun _ => MonoidHom.id _)
    (fun a => (x a).top) (fun a => (x a).coset.generators)
    h.degree h.topDegree h.cover h.top (fun a => (q a).val) hq

theorem induced (q : ∀ a, (x a).Q)
    (hq : Scan.Table Γ (fun a => (x a).numbered.action (q a))) :
    Scan.Table Γ (fun a => (x a).induced.toPerm (q a)) :=
  h.orbits.descend (fun a => (x a).restricted.toPerm ((x a).pick (q a)))
    (fun a => (x a).induced.toPerm (q a))
    (h.acting _ (h.pick q hq)) (fun a => agrees (x a) (q a))

theorem rowGens : PermList Γ (fun a => (x a).numbered.gens.map (x a).induced.toPerm) := by
  let l := fun a => (x a).numbered.gens
  let t := fun a => (l a).length
  let v := fun a => ⇑(x a).numbered.action
  apply Atom.Probe.mapTables (l := l) (fun a => (x a).induced.toPerm)
    (h.topGens.count.congr fun _ => List.length_map _)
  exact (h.liftFin t).induced (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := v) h.topGens h.topDegree)

end Known

end GI.RAM.Quartic.Focus.Match

