module

public import Isomorphism.LogSquared.ProjectionRAM.Return
public import Isomorphism.LogSquared.ProjectionRAM.First
public import Isomorphism.First.Quartic.Projection.Inflation.Plan.Mode

@[expose] public section

/-! # Recover the two endpoint lists and the incoming coset from one line -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.ShortRead
namespace Site
variable {u : ∀ i, Site (q i)}

namespace Read
variable (h : Read Γ u)
include h

theorem reindex {β : Type} (f : β → α) :
    Read (Γ.reindex f) (q := fun i => q (f i)) (fun i => u (f i)) :=
  ⟨⟨h.given.given.reindex f,h.given.bound.reindex f⟩,h.row.reindex f,h.pairs.reindex f⟩

theorem ends : Word Γ (fun i => slice (u i).B) ∧ Word Γ (fun i => slice (u i).U) := by
  apply Fields.split
  apply (h.row.drop (Num.const Γ 2)).congr
  intro i
  dsimp only [line,Inflation.row]
  rw [← Inflation.Plan.tag_length (u i).mode,List.drop_left]

theorem full : Word Γ (fun i =>
    GI.RAM.QuarticProjection.Cyclic.pairs (q i).x.t (u i).z.data) :=
  (Engine.Pairs.convert (fun i => (q i).x) (fun i => (u i).z.data) h.given.given.n).mp h.pairs

end Read

variable (main : GI.CFSG) (K : GI.LogSquared.Cyclic.Block)

def factor (y : Site x) (v : PerfectStep y.B y.U) :
    GI.RAM.QuarticProjection.SingleExponential.Chief.Case :=
  ⟨x.x.d,x.x.hd,main.factors,x.N,x.x.t,y.B,y.U,v,y.z⟩

theorem seen (h : Read Γ u) (v : ∀ i, PerfectStep (u i).B (u i).U) :
    Selected.Seen Γ (fun i => factor main (u i) (v i)) := by
  have a := h.given.given
  have p := parseExact (p := fun i => (q i).x.t.packet) a.single
  exact ⟨Selected.Shown.read _ p.degree p.gens h.ends.1 h.ends.2 a.degree a.scale,p.blocks,h.full⟩

end Site

end GI.LogSquared.ProjectionRAM
end
