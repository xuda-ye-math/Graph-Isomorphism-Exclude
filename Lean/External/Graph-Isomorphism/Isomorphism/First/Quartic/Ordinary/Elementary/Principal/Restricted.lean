module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Points

@[expose] public section

/-!
# The comparison request from two visible type projectors

The source stabilizer acts on the ordered supported points. This
calculates the last previously external column of the comparison
packet. The support width comes from the same roster.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First GI.RAM.First.Image GI.Vector.Affine.Frame.Types GI.Abelian.Types

namespace Source

variable (s : Source) (a : s.Label)

theorem site_move (g : stabilizer a) (i : Fin (s.support a)) :
    s.siteMap a (s.localAction a g i) = s.point g.val (s.siteMap a i) := by
  let e := s.scan.siteNumber a
  let D := s.task.localPoints s.x.F s.q.inside s.active
  let R := D.onSite (GI.Vector.Affine.semisimple_normal s.task.leaf.simple _) a
  change (e.symm (e (R.toPerm g (e.symm i)))).val = _
  rw [Equiv.symm_apply_apply]
  change (s.point g.val⁻¹)⁻¹ (s.siteMap a i) = _
  rw [map_inv,inv_inv]

end Source

variable {α : Type} {Γ : Formula.Context α}

namespace Fields

variable {u : α → Source} (h : Fields Γ u)
    (a : ∀ i, (u i).Label) (ha : Word Γ (fun i => (u i).projection (a i)))

include h ha

theorem localTable (g : ∀ i, stabilizer (a i))
    (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i).val)) :
    Scan.Table Γ (fun i => (u i).localAction (a i) (g i)) :=
  Numbering.restrict (fun i => (u i).siteMap (a i)) (h.siteMap a ha)
    (fun i => (u i).siteMap_injective (a i))
    (fun i => (u i).point (g i).val) (fun i => (u i).localAction (a i) (g i))
    (fun i => (u i).site_move (a i) (g i)) (h.point _ hg)

theorem stabilizerTables : PermList Γ (fun i =>
    ((u i).component (a i)).gens.map (fun g => Jobs.cover (u i).N g.val)) := by
  have hg := h.leaf.typeStabilizer (fun i => (u i).view) (fun i => (u i).gamma)
    (fun i => (u i).task.leaf.simple) (fun i => (u i).task.leaf.positive) h.count a ha
  apply Word.congr hg
  intro i
  exact congrArg (Codec.permutation _).list.put (componentGenerators
    (u i).N (u i).gamma (u i).task.leaf.simple (u i).task.leaf.positive (a i)
    (Jobs.cover (u i).N)).symm

theorem localTables :
    PermList Γ (fun i => ((u i).component (a i)).gens.map ((u i).localAction (a i))) := by
  let l := fun i => ((u i).component (a i)).gens
  let f := fun i (g : stabilizer (a i)) => Jobs.cover (u i).N g.val
  let k := fun i => (l i).length
  have hl := h.stabilizerTables a ha
  have count := Atom.Probe.count (l := l) (f := f) hl
  have entries := Atom.Probe.entries (l := l) (f := f) hl h.leaf.degree
  exact Atom.Probe.mapTables (l := l) (fun i => ⇑((u i).localAction (a i))) count
    ((h.liftFin k).localTable (fun z => a z.1) (ha.liftFin k)
      (fun z => (l z.1).get z.2) entries)

end Fields

theorem Seen.comparisonWord {u : α → Origin} (h : Seen Γ u)
    (a b : ∀ i, (u i).Label)
    (ha : Word Γ (fun i => (u i).projection (a i)))
    (hb : Word Γ (fun i => (u i).projection (b i))) :
    Word Γ (fun i => (u i).comparison (a i) (b i)) :=
  h.comparison a b ha hb (h.data.support a ha) (h.data.localTables a ha)


theorem Seen.comparisonAt {u : α → Origin} (h : Seen Γ u)
    (a b : ∀ i, (u i).Index)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => (u i).comparison ((u i).roster.get (a i)) ((u i).roster.get (b i))) :=
  h.comparisonWord _ _ (h.data.projection a ha) (h.data.projection b hb)


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
