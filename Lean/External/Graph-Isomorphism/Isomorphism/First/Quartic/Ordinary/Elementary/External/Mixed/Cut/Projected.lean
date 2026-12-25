module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Rows

@[expose] public section

/-!
# Producing the actual generators of the retained child
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

namespace Batch

variable (b : Batch)

abbrev inside := internalGenerators b.H b.kernel
  (b.x.N.A.kernelList_spec b.x.N.η b.roll b.i b.actual b.x.N.R.actual_top).1

abbrev inner := b.u.comp b.H.subtype

abbrev next := b.x.N.A.projectedGenerators b.x.N.η b.roll b.i b.actual b.x.N.R.actual_top

theorem numbered : b.inside.map b.inner = b.kernel.map b.u := Prime.internal_map _ _ _ _

theorem projected : b.next.map (b.x.actualParent b.i) =
    b.inside.map (fun g => b.x.amb (b.remainder g).val) := by
  unfold next Layout.projectedGenerators
  erw [List.map_map]
  rfl

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h

theorem inside : PermList Γ (fun i => (b i).inside.map (b i).inner) :=
  Word.congr h.generators fun i => congrArg (Codec.permutation _).list.put (b i).numbered.symm

theorem projectOne (g : ∀ i, (b i).H)
    (hg : Scan.Table Γ (fun i => (b i).inner (g i))) :
    Scan.Table Γ (fun i => (b i).x.amb ((b i).remainder (g i)).val) :=
  h.projected g hg

theorem each (l : ∀ i, List (b i).H) (hl : PermList Γ (fun i => (l i).map (b i).inner)) :
    Scan.Table (Γ.bindFin fun i => (l i).length) (fun z =>
      (b z.1).x.amb ((b z.1).remainder ((l z.1).get z.2)).val) := by
  let n := fun i => (l i).length
  have rows := Atom.Probe.entries (l := l) (f := fun i => (b i).inner) hl h.visible.total
  exact (h.liftFin n).projectOne (fun z => (l z.1).get z.2) rows

theorem projection :
    PermList Γ (fun i => (b i).next.map ((b i).x.actualParent (b i).i)) := by
  let s := fun i => (b i).inside
  have w := Atom.Probe.mapTables (Γ := Γ) (l := s) (fun i g => (b i).x.amb ((b i).remainder g).val)
    (Atom.Probe.count (l := s) (f := fun i => (b i).inner) h.inside)
    (h.each s h.inside)
  exact Word.congr w fun i => congrArg (Codec.permutation _).list.put (b i).projected.symm

theorem actual :
    PermList Γ (fun i => ((b i).x.childR (b i).i).actual.map ((b i).x.childAct (b i).i)) :=
  h.visible.actualStep (fun i => (b i).i) h.shown h.projection

theorem ambient :
    PermList Γ (fun i => ((b i).x.childR (b i).i).ambient.map ((b i).x.childAmb (b i).i)) :=
  h.visible.ambientStep (fun i => (b i).i) h.shown

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

