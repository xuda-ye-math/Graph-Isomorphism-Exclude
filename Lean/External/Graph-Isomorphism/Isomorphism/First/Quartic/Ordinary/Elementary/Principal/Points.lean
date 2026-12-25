module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Sites
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.View

@[expose] public section

/-!
# The point column on a linear leaf

The first wreath coordinate is a permutation of the points of the
original cover. Read it with the order of the paired entry and then
transfer it to arbitrary elements of the leaf.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image

namespace Source

variable (s : Source)

abbrev point := s.x.u.cover.group.subtype.comp s.task.first
abbrev ambient := Affine.numbered (s.x.u.single s.a.hd) s.task.entry.pair

def ambientView : Affine.Descent.View s.M s.ambient where
  e := finSumFinEquiv
  points := Solvable.pair_order _
  action := by
    let t := s.x.u.single s.a.hd
    have h : t.pairDomain.ρ.toPerm =
        (Equiv.Perm.sumCongrHom _ _).comp (t.faithful.prodMap t.faithful) :=
      RightAction.toPerm_ofPerm _
    have he : finSumFinEquiv.permCongrHom.toMonoidHom.comp s.M.π.toPerm = s.ambient := by
      change (finSumFinEquiv.permCongrHom.toMonoidHom.comp
        (t.pairDomain.ρ.toPerm.comp (listGroup s.task.entry.pair.generators).subtype)) = _
      rw [h]
      rfl
    intro g y
    rw [← he]
    change finSumFinEquiv (s.M.π.toPerm g y) =
      finSumFinEquiv (s.M.π.toPerm g (finSumFinEquiv.symm (finSumFinEquiv y)))
    rw [Equiv.symm_apply_apply]

def onLeaf : Affine.Descent.View s.N (s.ambient.comp s.task.leaf.source.embed) :=
  Layers.Affine.Route.restrict s.ambientView s.task.leaf.source s.live.point_order

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

set_option maxHeartbeats 850000 in
theorem points :
    PermList Γ (fun i => (u i).N.gens.map (u i).point) := by
  let t := fun i => (u i).x.u.single (u i).a.hd
  let ρ := fun i => (u i).ambient.comp (u i).task.leaf.source.embed
  let l := fun i => (u i).N.gens
  let k := fun i => (l i).length
  have hs := h.chart.toSlot
  have hw : PermList Γ (fun i => (l i).map (ρ i)) := by
    apply Word.congr h.leaf.perms
    exact fun i => Layers.Affine.Route.cover_list (u i).onLeaf (l i)
  have hy := Atom.Probe.entries (l := l) (n := fun i => (t i).points + (t i).points)
    (f := fun i => ⇑(ρ i)) hw (hs.points.add hs.points)
  have hl := (hs.lift k).entries (fun z => ((u z.1).task.leaf.source.embed
    ((l z.1).get z.2)).val) hy
  exact Atom.Probe.mapTables (l := l) (fun i => ⇑(u i).point) h.leaf.count hl.1

theorem point (g : ∀ i, (u i).N.G)
    (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i))) :
    Scan.Table Γ (fun i => (u i).point (g i)) :=
  Affine.TopOnly.Columns.forward (fun i => Jobs.cover (u i).N)
    (fun i => (u i).point) (fun i => (u i).N.gens) (fun i => (u i).view.faithful)
    h.leaf.degree h.size h.leaf.perms h.points g
    (fun i => (u i).N.generated.symm ▸ Subgroup.mem_top _) hg

end Fields


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
