module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Lift

@[expose] public section

/-!
# Synchronized lifts of a top element and the remaining patches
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

variable (s : Source) (w : s.Grid) (q : s.Top)

abbrev chosen := Projection.Recovery.chosen s.quotient s.N.action w q
abbrev packed := s.recovery.pack s.N.action w q
abbrev singles := s.recovery.singles s.N.action w s.roster q

end Source

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h

variable (q : ∀ i, (u i).Top) (hq : Scan.Table Γ (fun i => (q i).val))
include hq

theorem chosen (a : ∀ i, (u i).Label)
    (ha : Num Γ (fun i => ((u i).number (a i)).val)) :
    Word Γ (fun i => Jobs.vectorReply (u i).N ((u i).chosen (w i) (q i) (a i))) :=
  h.entry a (fun i => (u i).letter.act (a i) (q i)) ha (h.fields.topIndex q hq a ha)

theorem atIndex :
    Word (Γ.bindFin fun i => (u i).roster.length) (fun z => Jobs.vectorReply
      (u z.1).N ((u z.1).chosen (w z.1) (q z.1) ((u z.1).roster.get z.2))) := by
  let k := fun i => (u i).roster.length
  let a := fun z : Σ i, Fin (k i) => (u z.1).roster.get z.2
  exact (h.liftFin k).chosen (fun z => q z.1) (hq.liftFin k) a h.fields.indexAt

theorem packed :
    Signal Γ u (fun i => (u i).packed (w i) (q i)) := by
  let k := fun i => (u i).roster.length
  let a := fun z : Σ i, Fin (k i) => (u z.1).roster.get z.2
  have hr := h.atIndex q hq
  let ys := fun z : Σ i, Fin (k i) => (u z.1).chosen (w z.1) (q z.1) (a z)
  have ht := (h.fields.liftFin k).selected ys hr (fun z => q z.1) (hq.liftFin k)
  refine ⟨h.fields,?_⟩
  apply Atom.Probe.mapTables (l := fun i => (u i).roster) (fun i b =>
    Jobs.cover (u i).N ((u i).row ((u i).packed (w i) (q i)) b)) h.fields.count
  apply Word.congr ht
  intro z
  rfl

theorem singles :
    PermList Γ (fun i => ((u i).singles (w i) (q i)).map (u i).chart.map) := by
  let k := fun i => (u i).roster.length
  let a := fun z : Σ i, Fin (k i) => (u z.1).roster.get z.2
  have hr := h.atIndex q hq
  let ys := fun z : Σ i, Fin (k i) => (u z.1).chosen (w z.1) (q z.1) (a z)
  let l := fun i a => (u i).recovery.kernel ((u i).chosen (w i) (q i) a)
  have hk := (h.fields.liftFin k).entryKernel ys hr
  have hs := (h.fields.liftFin k).patchesAt printImage a h.fields.indexAt
    (fun z => l z.1 (a z)) hk
  have he := Batch.collect (fun i => (u i).roster)
    (fun i a => (l i a).map ((u i).single a)) (fun i => (u i).image) h.fields.count hs
  exact Batch.codec (xs := fun i => (u i).singles (w i) (q i))
    (fun i => Codec.permutation (u i).width) (fun i => ⇑(u i).chart.map) he

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
