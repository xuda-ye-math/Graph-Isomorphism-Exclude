module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Owners

@[expose] public section

/-!
# The generator records in an orbit request

Each row contains the permutation of the entire chart, its
restriction to the top, and the induced permutation of orbit
labels. The last column is recovered from the known top action.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

private theorem project_map {U V W : Type}
    (x : List U) (y : List V) (a : U → V) (b : V → W) (c : U → W)
    (he : y = x.map a) (hf : b ∘ a = c) : y.map b = x.map c := by
  rw [he,List.map_map,hf]

private theorem writeRows {α : Type} {Γ : Formula.Context α} {G Y : α → Type}
    [∀ i, Group (G i)] {n : α → ℕ} (g : ∀ i, G i →* Perm (n i))
    (l : ∀ i, List (G i)) (c : ∀ i, Codec (Y i)) (f : ∀ i, G i → Y i)
    (hn : Num Γ n) (hl : PermList Γ (fun i => (l i).map (g i)))
    (emit : ∀ (k : α → ℕ) (x : ∀ z : Σ i, Fin (k i), G z.1),
      Scan.Table (Γ.bindFin k) (fun z => g z.1 (x z)) →
      Word (Γ.bindFin k) (fun z => (c z.1).put (f z.1 (x z)))) :
    Word Γ (fun i => (c i).list.put ((l i).map (f i))) := by
  have hv := Atom.Probe.count (l := l) (f := fun i => ⇑(g i)) hl
  have he := Atom.Probe.entries (l := l) (f := fun i => ⇑(g i)) hl hn
  have hu := emit (fun i => (l i).length) (fun j => (l j.1).get j.2) he
  exact Principal.Batch.codec (xs := l) c f
    (Principal.Batch.build l (fun i a => (c i).put (f i a)) hv hu)

namespace Source

variable (u : Source)

abbrev basis : List u.Cover := u.numberedChart.gens

def rowCodec := (Codec.permutation u.dim).pair
  ((Codec.permutation u.s.x.F.degree).pair Codec.nat.list)

def fullRow : u.Cover → Perm u.dim × Perm u.s.x.F.degree × List ℕ :=
  Jobs.chartRow u.direct u.layout u.readout

theorem direct_top : u.direct.top = u.theta := rfl

private theorem row_put {m n : ℕ} (x : Perm m) (y : Perm n) (l : List ℕ) :
    ((Codec.permutation m).pair ((Codec.permutation n).pair Codec.nat.list)).put (x,y,l) =
      (Codec.permutation m).put x ++ ((Codec.permutation n).put y ++ Codec.nat.list.put l) := rfl

theorem record_eq (g : u.Cover) :
    (Codec.permutation u.dim).put g.val ++
      ((Codec.permutation u.s.x.F.degree).put (u.exposedTop g) ++
       (Codec.permutation u.L.count).put (u.topAction (u.theta g))) =
    u.rowCodec.put (u.fullRow g) := by
  rw [u.slot_record]
  unfold rowCodec fullRow Jobs.chartRow
  rw [u.displayed,u.direct_top,row_put,Subgroup.subtype_apply]
  exact congrArg (fun p => (Codec.permutation u.dim).put g.val ++
      ((Codec.permutation u.s.x.F.degree).put p ++
       Codec.nat.list.put (u.direct.rows.map fun i => Jobs.slot u.direct (u.layout.slots g (some i)))))
    (MonoidHom.comp_apply u.readout u.theta g)

abbrev generation : u.Sync →* u.Cover := u.fullChart.rangeRestrict
abbrev inserted : List u.Sync :=
  u.quotientRows.insertAll (List.finRange _) (fun _ => u.membersOfKernel)

theorem roots_source : u.direct.roots = u.inserted.map u.generation := by
  dsimp only [direct,Elementary.Task.orbitPresentation,Elementary.Task.orbitRoots,
    inserted,generation,quotientRows,membersOfKernel,Fiber,π,fullChart,Principal.Source.gamma,
    Principal.Source.task,task]
  rfl

theorem roots_eq :
    u.direct.roots.map u.direct.view.ρ.toPerm =
    (u.quotientRows.insertAll (List.finRange _) (fun _ => u.membersOfKernel)).map u.fullChart := by
  rw [u.displayed]
  exact project_map u.inserted u.direct.roots u.generation u.Cover.subtype u.fullChart
    u.roots_source rfl

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem record (g : ∀ i, (u i).Cover)
    (hg : Scan.Table Γ (fun i => (u i).Cover.subtype (g i))) :
    Word Γ (fun i => (u i).rowCodec.put ((u i).fullRow (g i))) := by
  have ht := h.chartTop g hg
  have ha := h.actionColumn.element (fun i => (u i).theta (g i)) ht
  exact Word.congr (Word.append hg (Word.append ht ha)) fun i => (u i).record_eq (g i)

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

theorem chartBasis : PermList Γ (fun i => (u i).basis.map (u i).Cover.subtype) :=
  h.chart_columns hw

theorem generatorRowsFrom (l : ∀ i, List (u i).Cover)
    (hl : PermList Γ (fun i => (l i).map (u i).Cover.subtype)) :
    Word Γ (fun i => (u i).rowCodec.list.put ((l i).map (u i).fullRow)) := by
  exact writeRows (fun i => (u i).Cover.subtype) l (fun i => (u i).rowCodec)
    (fun i => (u i).fullRow) (h.chartDegree hw) hl
    (fun k => (h.liftFin k).record)

theorem generatorRows : Word Γ (fun i => (u i).rowCodec.list.put
    ((u i).basis.map (u i).fullRow)) :=
  h.generatorRowsFrom hw (fun i => (u i).basis) (h.chartBasis hw)

theorem roots :
    PermList Γ (fun i => (u i).direct.roots.map (u i).direct.view.ρ.toPerm) := by
  have hr := h.insertAll hw (fun i _ => (u i).membersOfKernel)
    (h.fiberGens.liftFin (fun i => (List.finRange (u i).L.count).length))
  exact Word.congr hr fun i => congrArg (Codec.permutation _).list.put (u i).roots_eq.symm

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
