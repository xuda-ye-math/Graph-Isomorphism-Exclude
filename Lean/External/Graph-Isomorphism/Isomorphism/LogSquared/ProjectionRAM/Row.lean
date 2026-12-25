module

public import Isomorphism.LogSquared.ProjectionRAM.Dialog
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold
public import GIMachine.First.Quartic.LabelCells.Unframe
public import GIReduce.Bound.SingleExponential.Inflation.Walk

@[expose] public section

/-! # Local exchanges on the zero-threshold chief series -/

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

structure Site (x : One j) where
  B : x.x.Slice
  U : x.x.Slice
  hb : x.x.t.J.cover.denominator ≤ B.group
  hu : B.group ≤ U.group
  mode : Mode 0 B U
  z : x.x.t.AtSlice U
  short : x.x.short z.data

namespace Site

variable (u : Site x)

def line := row u.B u.U u.mode
def input := x.x.pairs u.z.data

structure Result where
  out : x.x.t.AtSlice u.B
  short : x.x.short out.data
  log : Script

def Result.answer {u : Site x} (r : Result u) := x.x.pairs r.out.data

abbrev Step (j : ℕ) := ∀ {x : One j} (u : Site x), u.Result

structure Read (Γ : Formula.Context α) (u : ∀ i, Site (q i)) : Prop where
  given : One.Reads Γ q
  row : Word Γ (fun i => (u i).line)
  pairs : Word Γ (fun i => (u i).input)

def Runs (s : Step j) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {z : β → One j} (u : ∀ i, Site (z i)),
    Read Δ u → Plays Δ (fun i => (s (u i)).log) (fun i => (s (u i)).answer)

end Site

end GI.LogSquared.ProjectionRAM
end
