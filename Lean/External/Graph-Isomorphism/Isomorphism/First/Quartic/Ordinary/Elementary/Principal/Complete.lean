module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Pack

@[expose] public section

/-!
# The synchronized coset in the numbered chart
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

variable (s : Source) (w : s.Grid)

abbrev TopCoset := GeneratorCoset s.Top
abbrev ChartCoset := GeneratorCoset s.Cover
abbrev TopAnswer := GI.Tables.Answer s.Top
abbrev ChartAnswer := GI.Tables.Answer s.Cover

def completion (c : s.TopCoset) :=
  complete c (s.packed w) (s.singles w c.rep)

abbrev allowed (t : s.TopAnswer) := s.recovery.values s.N.action w s.roster t s.chart

def difference (c : s.TopCoset) (q : s.Top) :=
  s.packed w (q*c.rep) * (s.packed w c.rep)⁻¹

theorem completion_list (c : s.TopCoset) :
    (s.completion w c).generators.map s.chart.map =
    c.generators.map (fun q => s.chart.map (s.difference w c q)) ++
      (s.singles w c.rep).map s.chart.map := by
  rw [completion,complete,List.map_append,List.map_map]
  rfl

theorem solution (c : s.TopCoset) :
    s.allowed w (some c) = some ((s.completion w c).project s.encode) := rfl

end Source

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h

variable (c : ∀ i, (u i).TopCoset)
    (hc : Word Γ (fun i => ShortRead.Pullback.coset (u i).readout (c i)))
include hc

theorem difference (q : ∀ i, (u i).Top) (hq : Scan.Table Γ (fun i => (q i).val)) :
    Scan.Table Γ (fun i => (u i).chart.map ((u i).difference (w i) (c i) (q i))) := by
  have hr := (ShortRead.Pullback.parts (fun i => (u i).readout) c h.fields.degree hc).2
  have hp := (h.packed (fun i => q i * (c i).rep) (hq.mul hr h.fields.degree)).permutation
  have hy := (h.packed (fun i => (c i).rep) hr).permutation
  apply Word.congr (hp.mul (hy.inv h.fields.width) h.fields.width)
  intro i
  simp only [Source.difference,map_mul,map_inv]

theorem initial :
    PermList Γ (fun i => (c i).generators.map fun q =>
      (u i).chart.map ((u i).difference (w i) (c i) q)) := by
  let l := fun i => (c i).generators
  let k := fun i => (l i).length
  have hl := (ShortRead.Pullback.parts (fun i => (u i).readout) c h.fields.degree hc).1
  have hn := Atom.Probe.count (l := l) (f := fun i => ⇑(u i).readout) hl
  have he := Atom.Probe.entries (l := l) (f := fun i => ⇑(u i).readout) hl h.fields.degree
  have hh := (h.liftFin k).difference (fun z => c z.1) (hc.liftFin k)
    (fun z => (l z.1).get z.2) he
  exact Atom.Probe.mapTables (l := l)
    (fun i q => (u i).chart.map ((u i).difference (w i) (c i) q)) hn hh

theorem completion :
    Word Γ (fun i => ShortRead.Pullback.coset (u i).Cover.subtype
      (((u i).completion (w i) (c i)).project (u i).encode)) := by
  have hr := (ShortRead.Pullback.parts (fun i => (u i).readout) c h.fields.degree hc).2
  have hs := h.singles (fun i => (c i).rep) hr
  have hg : PermList Γ (fun i => ((u i).completion (w i) (c i)).generators.map
      (u i).chart.map) := by
    apply Word.congr ((h.initial c hc).append hs)
    intro i
    exact congrArg (Codec.permutation _).list.put ((u i).completion_list (w i) (c i)).symm
  have hp := (h.packed (fun i => (c i).rep) hr).permutation
  apply (Word.append hg hp).congr
  intro i
  dsimp only [ShortRead.Pullback.coset,GeneratorCoset.project]
  erw [List.map_map]
  rfl

omit hc in
theorem allowed (t : ∀ i, (u i).TopAnswer)
    (ht : Word Γ (fun i => Jobs.response (u i).readout (t i))) :
    Word Γ (fun i => Jobs.response (u i).Cover.subtype ((u i).allowed (w i) (t i))) := by
  have hc := ShortRead.Pullback.content (fun i => (u i).readout) t h.fields.degree ht
  have hp := h.completion (fun i => (t i).getD ⟨[],1⟩) hc
  apply (ht.iteTop ((Word.bit Γ true).append hp) (Word.bit Γ false)).congr
  intro i
  cases t i <;> rfl

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
