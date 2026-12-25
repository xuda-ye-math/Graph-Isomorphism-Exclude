module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Owners
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Batch

@[expose] public section

/-!
# Writing the complete chart packet after projection

Each generator is accompanied by the restriction to the top segment
and its induced action on the label slots. The chart masks and both
normalized sides use the very same faithful action.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Batch (codec build)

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
  exact codec (xs := l) c f
    (build l (fun i a => (c i).put (f i a)) hv hu)

namespace Query

variable (q : Query) (h : q.a.gate)

abbrev basisRow := chartRow (q.C h) (q.L h) q.Top.subtype

theorem basisRow_eq (g : q.Cover) :
    (Codec.permutation q.chartDegree).put g.val ++
      ((Codec.permutation q.dimension).put (q.readout h g) ++
        Codec.nat.list.put ((q.C h).rows.map (q.moving h g))) =
    (ChartRAM.rowCodec q.chartDegree q.dimension).put (q.basisRow h g) := by
  unfold basisRow chartRow
  rw [q.chartView_eq]
  rfl

theorem copies_eq :
    (q.copies q.fiberRoots).map q.chart = (q.C h).roots.map (q.C h).view.ρ.toPerm := by
  rw [q.chartView_eq]
  change _ = ((q.copies q.fiberRoots).map q.chart.rangeRestrict).map q.Cover.subtype
  rw [List.map_map]
  rfl

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

variable (valid : ∀ a, (x a).a.gate)

theorem chartRowWord (g : ∀ a, (x a).Cover)
    (hg : Scan.Table Γ (fun a => (g a).val)) :
    Word Γ (fun a => (ChartRAM.rowCodec (x a).chartDegree (x a).dimension).put
      ((x a).basisRow (valid a) (g a))) :=
  Word.congr (Word.append hg (Word.append (h.readout valid g hg) (h.chartMotion valid g hg)))
    (fun a => (x a).basisRow_eq (valid a) (g a))

theorem chartRows : Word Γ (fun a =>
    (ChartRAM.rowCodec (x a).chartDegree (x a).dimension).list.put
      (((x a).basis (valid a)).map ((x a).basisRow (valid a)))) := by
  exact writeRows (fun a => (x a).Cover.subtype) (fun a => (x a).basis (valid a))
    (fun a => ChartRAM.rowCodec (x a).chartDegree (x a).dimension)
    (fun a => (x a).basisRow (valid a)) h.chartDegree (h.basis valid)
    (fun m g hg => (h.liftFin m).chartRowWord (fun z => valid z.1) g hg)

theorem chartHeader : Word Γ (fun a =>
    Codec.nat.list.put [(x a).chartDegree,(x a).dimension,(x a).fiberRoots.length]) := by
  have hl := h.fiberRoots.count.congr (fun _ => List.length_map _)
  exact (Num.const Γ 3).put.append (h.chartDegree.put.append
    (h.jointDegree.put.append (hl.put.append (Word.const Γ []))))

theorem chartRoots : PermList Γ (fun a =>
    ((x a).C (valid a)).roots.map ((x a).C (valid a)).view.ρ.toPerm) :=
  Word.congr h.rootCopies (fun a => congrArg (Codec.permutation _).list.put
    ((x a).copies_eq (valid a)))

theorem chartHidden : PermList Γ (fun a =>
    ((x a).C (valid a)).invisible.map ((x a).C (valid a)).view.ρ.toPerm) := by
  apply Word.congr (h.hidden valid)
  intro a
  dsimp only
  rw [(x a).chartView_eq (valid a)]
  rfl

variable (c : ∀ a, GeneratorCoset (x a).Top)
    (fit : ∀ a, (x a).MatchesCoset (c a))
    (hc : Word Γ (fun a => Pullback.coset (x a).Top.subtype (c a)))

include valid fit hc

set_option maxHeartbeats 800000 in
theorem chartData : ChartRAM.Data Γ (fun a => (x a).X (valid a) (c a)) := by
  refine ⟨h.parent.measure,h.chartHeader,h.chartIndices valid,h.chartOwners valid,
    h.chartRows valid,h.chartRoots valid,h.chartHidden valid,?_,?_⟩
  · apply Word.congr (h.firstSide valid c fit hc)
    intro a
    dsimp only [Query.X,ChartRAM.Query.ofChart,ChartRAM.Query.first,ChartRAM.Query.cover]
    rw [(x a).chartView_eq (valid a)]
  · apply Word.congr (h.secondSide valid c fit hc)
    intro a
    dsimp only [Query.X,ChartRAM.Query.ofChart,ChartRAM.Query.second,ChartRAM.Query.cover]
    rw [(x a).chartView_eq (valid a)]
    rfl

end Data

end GI.Quartic.Large.Linear.Jobs.Join
