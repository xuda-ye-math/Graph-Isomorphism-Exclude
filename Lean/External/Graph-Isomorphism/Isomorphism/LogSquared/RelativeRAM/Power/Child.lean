module

public import Isomorphism.LogSquared.RelativeRAM.Power.Tag

@[expose] public section

/-! # Read paired columns of the compressed child action on a successful arrow -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic

namespace Tag
variable (t : Tag)
abbrev raw (g : t.x.H) := First.Blocks.raw t.x.D.base t.p t.a t.c g
abbrev rows (g : t.x.H) := (t.window g).rows
abbrev shell (z : Cells (t.σ.stabilizer t.a) t.k) : Shell where
  x := t.y
  n := t.k
  m := _
  ρ := t.child.action
  σ := Star.labels t.D.base t.child.action t.S.part
  a := Star.origin t.D.base t.child.action t.S.part
  M := z
  E := t.E
  P := Star.plan t.D.base t.child.action t.S.part (Row.child_fixed t.p t.a t.fixed)
    t.S.point t.S.transitive t.S.refinement
abbrev sub (g : t.x.H) := t.shell (t.rows g)

end Tag

variable {t : α → Tag}
namespace TagData
variable (h : TagData Γ t)
include h
variable (b : ∀ i, (t i).row) (hb : Num Γ (fun i => (b i).val))
    (y : ∀ i, (t i).x.Coset) (ok : ∀ i, (t i).choice (t i).a (b i) = some (y i))
include hb ok

theorem raw : Word Γ (fun i => ((t i).raw (y i).rep).encode ++ []) := by
  let a := fun i => (t i).a
  have w := First.Align.Bundle.output_word (z := fun i => (t i).pair (a i) (b i))
    (h.data.bundle_word a b h.point hb)
  apply (w.drop (Num.const Γ 1)).congr
  intro i
  rw [Level.pair,output_wire,alignOutput,show transporter _ _ _ _ = _ from ok i,List.append_nil]
  rfl

theorem columns_child : Scan.Batch Γ (fun i => columns (t i).D.base (t i).child.action) :=
  Adjusted.reduced_word (fun i => Adjusted.of_scope (t i).D (t i).child.action)
    (Adjusted.header_word (v := fun i => (t i).raw (y i).rep) (h.raw b hb y ok))

theorem shift : Scan.Table Γ (fun i => (t i).x.D.base.action (y i).rep) :=
  Adjusted.transporter_word (v := fun i => (t i).raw (y i).rep) (h.raw b hb y ok)

end TagData

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
