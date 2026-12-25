module

public import Isomorphism.LogSquared.PrincipalRAM.Sites
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Blocks
public import GIReduce.Abelian.Types.Ordinary.Quartic.PrincipalLayout

@[expose] public section

/-!
# The two columns of the copied domain

A type may have many sites and an original point may support several
types. Enumerate the types first, and the kept points in each row
second. This is the order used by the chart's copied presentation.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Numbering
open Principal.Numbering

open GI.FiniteAlgebra

theorem siteProjection {F G V M I : Type} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    {L : GI.Abelian.Types.Layer σ ρ H I} [Finite V] {n : ℕ}
    {D : L.LocalPoints (Fin n)} (r : D.Scan) (l : List (Index ρ H)) :
    indices (fun j => (D.forget ((r.carriers l).get j)).2) =
      Codec.nat.list.put (l.flatMap fun a =>
        List.ofFn fun k : Fin (r.site a).length => ((r.siteNumber a).symm k).val.val) := by
  let f := fun y : D.Carrier => (D.forget y).2.val
  change Codec.nat.list.put (List.ofFn (f ∘ (r.carriers l).get)) = _
  rw [← List.map_ofFn,List.ofFn_get]
  apply congrArg Codec.nat.list.put
  rw [GI.Abelian.Types.Layer.LocalPoints.Scan.carriers,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  erw [List.map_map]
  let e := fun y : D.Site a => y.val.val
  change (r.site a).map e = List.ofFn (e ∘ (r.site a).get)
  rw [← List.map_ofFn,List.ofFn_get]

end Numbering

namespace Source

variable (s : Source)

abbrev D := s.task.localPoints s.x.F s.q.inside s.active
abbrev Carrier := s.D.Carrier
abbrev carriers := s.scan.carriers s.roster
abbrev Position := Fin s.carriers.length

abbrev place : s.Carrier ≃ s.Position :=
  s.scan.number s.roster (s.task.typeList_nodup s.x.F) (s.task.typeList_full s.x.F)

def tag (i : s.Position) : s.Index := s.number (s.carriers.get i).1
def old (i : s.Position) : Fin s.x.j.degree := (s.D.forget (s.carriers.get i)).2

set_option maxHeartbeats 800000 in
theorem place_get (i : s.Position) : s.carriers.get i = s.place.symm i := rfl

set_option maxHeartbeats 800000 in
theorem unique (i j : s.Position) (ht : s.tag i = s.tag j) (ho : s.old i = s.old j) :
    i = j := by
  apply s.place.symm.injective
  rw [← s.place_get,← s.place_get]
  apply s.D.forget_injective
  exact Prod.ext (s.number.injective ht) ho

theorem tags :
    Principal.Numbering.indices s.tag =
      Codec.nat.list.put (s.roster.flatMap fun a => List.replicate (s.support a) (s.number a).val) := by
  let f := fun y : s.Carrier => (s.number y.1).val
  change Codec.nat.list.put (List.ofFn (f ∘ s.carriers.get)) = _
  rw [← List.map_ofFn,List.ofFn_get]
  apply congrArg Codec.nat.list.put
  rw [carriers,GI.Abelian.Types.Layer.LocalPoints.Scan.carriers,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  erw [List.map_map]
  change (s.scan.site a).map (fun _ => (s.number a).val) = _
  rw [List.map_const']

theorem oldPoints :
    Principal.Numbering.indices s.old =
      Codec.nat.list.put (s.roster.flatMap fun a =>
        List.ofFn fun k : Fin (s.support a) => (s.siteMap a k).val) :=
  Numbering.siteProjection s.scan s.roster

theorem number_get (j : s.Index) : s.number (s.roster.get j) = j :=
  s.number.apply_symm_apply j

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem tags : Word Γ (fun i => Principal.Numbering.indices (u i).tag) := by
  let n := fun i => (u i).roster.length
  let a := fun z : Σ i, Fin (n i) => (u z.1).roster.get z.2
  have ha := (h.liftFin n).projection Sigma.snd (Num.finIndex Γ n)
  have hs := (h.liftFin n).support a ha
  have hv : Num (Γ.bindFin n) (fun z => ((u z.1).number (a z)).val) :=
    (Num.finIndex Γ n).congr fun z => congrArg Fin.val ((u z.1).number_get z.2).symm
  exact (Principal.Numbering.concatenate (fun i => (u i).roster)
    (fun i a => List.replicate ((u i).support a) ((u i).number a).val) h.count
    (Principal.Numbering.repeated hs hv)).congr fun i => (u i).tags.symm

theorem oldPoints : Word Γ (fun i => Principal.Numbering.indices (u i).old) := by
  let n := fun i => (u i).roster.length
  let a := fun z : Σ i, Fin (n i) => (u z.1).roster.get z.2
  have ha := (h.liftFin n).projection Sigma.snd (Num.finIndex Γ n)
  have hw := (h.liftFin n).siteMap a ha
  exact (Principal.Numbering.concatenate (fun i => (u i).roster)
    (fun i a => List.ofFn fun k : Fin ((u i).support a) => ((u i).siteMap a k).val)
    h.count hw).congr fun i => (u i).oldPoints.symm

theorem copiedSize : Num Γ (fun i => (u i).carriers.length) :=
  Principal.Numbering.size (fun i => (u i).tag) h.tags

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
