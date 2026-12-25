module

public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Interface
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Site
public import GIMachine.Quartic.Affine.Induced.Numbered

@[expose] public section

/-!
# Compatible permutation covers down to a leaf

The two copies of the original source are numbered in order. A leaf
retains that list of points and restricts the action by the source
embedding. These facts identify both of its required presentations.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation.Affine (numbered)

section

variable {d p m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M N : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}

def restrict (v : View M u) (s : M.Source N) (e : N.points = M.points) :
    View N (u.comp s.embed) where
  e := v.e
  points := e.symm ▸ v.points
  action := by
    intro g y
    change v.e (N.π.act y g⁻¹) = u (s.embed g) (v.e y)
    rw [s.same,map_inv]
    exact v.action (s.embed g) y

def canonical (v : View M u) : View M (Jobs.cover M) where
  e := M.number
  points := by
    have hm := v.size
    subst m
    rw [v.number_eq]
    exact v.points
  action := by
    intro g y
    change M.number (M.π.act y g⁻¹) =
      M.number (M.π.act (M.number.symm (M.number y)) g⁻¹)
    rw [Equiv.symm_apply_apply]

theorem cover_source (v : View M u) (s : M.Source N) (e : N.points = M.points) :
    (Jobs.cover M).comp s.embed = Jobs.cover N := by
  have hm := v.size
  subst m
  change M.numbered.toPerm.comp s.embed = N.numbered.toPerm
  rw [v.numbered_eq,(restrict v s e).numbered_eq]

theorem cover_list (v : View M u) (l : List M.G) :
    (Codec.permutation _).list.put (l.map (Jobs.cover M)) =
      (Codec.permutation _).list.put (l.map u) := by
  have hm := v.size
  subst m
  rw [← v.numbered_eq]
  rfl

end

variable {k : ℕ} (v : Site)

abbrev ambient := numbered (v.x.j.single v.x.hd) v.e.pair

def entryView : View v.e.frame (ambient v) where
  e := finSumFinEquiv
  points := GI.RAM.First.Quartic.Inflation.Solvable.pair_order _
  action := by
    let t := v.x.j.single v.x.hd
    have h : t.pairDomain.ρ.toPerm =
        (Equiv.Perm.sumCongrHom _ _).comp (t.faithful.prodMap t.faithful) :=
      RightAction.toPerm_ofPerm _
    have he : finSumFinEquiv.permCongrHom.toMonoidHom.comp v.e.frame.π.toPerm = ambient v := by
      change (finSumFinEquiv.permCongrHom.toMonoidHom.comp
        (t.pairDomain.ρ.toPerm.comp (listGroup v.e.pair.generators).subtype)) = _
      rw [h]
      rfl
    intro g y
    rw [← he]
    change finSumFinEquiv (v.e.frame.π.toPerm g y) =
      finSumFinEquiv (v.e.frame.π.toPerm g (finSumFinEquiv.symm (finSumFinEquiv y)))
    rw [Equiv.symm_apply_apply]

variable (q : Leaf v k)

def ordered (e : q.frame.points = v.e.frame.points) : View q.frame ((ambient v).comp q.source.embed) :=
  restrict (entryView v) q.source e

def view (e : q.frame.points = v.e.frame.points) : View q.frame (Jobs.cover q.frame) :=
  canonical (ordered v q e)

theorem compatible (e : q.frame.points = v.e.frame.points) :
    (Jobs.cover v.e.frame).comp q.source.embed = Jobs.cover q.frame :=
  cover_source (entryView v) q.source e

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route
