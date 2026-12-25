module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutFind

@[expose] public section

/-! # Select the first transporter in the short-row orbit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

namespace CutRow
variable (b : CutRow)

def accepts (j : b.a.ShortRow b.r) (g : b.a.fixedGroup) := decide (b.act.act b.k g = j)

def anchor (j : b.a.ShortRow b.r) := b.reach.find? (b.accepts j)

namespace Display
variable {b : α → CutRow}

variable (h : Display Γ b)
include h

variable (j : ∀ i, (b i).a.ShortRow (b i).r)
    (u : LightMask Γ (fun i => (b i).a) (fun i => (j i).val))

include u

theorem accepts (g : ∀ i, (b i).a.fixedGroup) (hg : Scan.Table Γ (fun i => (b i).f (g i))) :
    Num Γ (fun i => bit ((b i).accepts (j i) (g i) = true)) := by
  have w := h.names.moveRow (fun i => (b i).k) h.mask g hg
  apply (Cover.Shown.equal w u).congr
  intro i
  have eq : (b i).accepts (j i) (g i) = true ↔
      ((b i).act.act (b i).k (g i)).val = (j i).val :=
    decide_eq_true_iff.trans Subtype.ext_iff
  exact congrArg bit (propext eq.symm)

theorem locate :
    Num Γ (fun i => bit ((b i).anchor (j i) = none)) ∧
    ∀ g : ∀ i, (b i).a.fixedGroup, (∀ i, (b i).anchor (j i) = some (g i)) →
      Scan.Table Γ (fun i => (b i).f (g i)) := by
  refine lookupRows (fun i => (b i).f) (fun i => (b i).reach)
    (fun i => (b i).accepts (j i)) h.names.total h.orbit ?_
  intro β Δ e inc g hg
  have h' : Display Δ (fun i => b (e i)) := h.pull inc
  exact h'.accepts (fun i => j (e i)) (Word.pull u e inc.port inc.value) g hg

end Display

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
