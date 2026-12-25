module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Point

@[expose] public section

/-! # A complete paired label packet in the natural mode -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.RAM.First.Quartic GI.RAM.ShortRead
open GI.Graph.FirstPlans.Frame.Layers (columns header)
open GI.RAM.First.Direct.Coordinate
open GI.Tables.Label.Columns
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

variable (c : ∀ i, Work.Chart (p i) (y i))
    (a : ∀ i, 1 < (y i).degree)

theorem action : Direct.Coordinate.Action Γ (fun i => Work.part (p i) (y i))
    (fun i => ((c i).col (p i) (y i) (a i)).points) := by
  intro k g hg
  have d := h.pull (e := Sigma.fst) (Δ := Γ.bindFin k) ⟨some,fun _ _ => rfl⟩
  exact d.points (fun z => c z.1) (fun z => a z.1) g hg

theorem paired : Scan.Batch Γ (fun i => Direct.Coordinate.pairs
    (Work.part (p i) (y i)) ((c i).col (p i) (y i) (a i)).labels) :=
  FactorPlay.pairedColumns (u := fun i => Work.part (p i) (y i)) h.size
    (fun i => (c i).col (p i) (y i) (a i)) h.extension
    (h.seeded.count.mul (h.chart c).1) (h.action c a)

theorem packet : Word Γ (fun i => Direct.Coordinate.wire (Work.part (p i) (y i))
    ((c i).col (p i) (y i) (a i)).labels 2) := by
  let z := fun i => (c i).col (p i) (y i) (a i)
  have hb := (h.chart c).1
  have hm := h.seeded.count
  have hn := hm.mul hb
  have ps := both_parents (u := fun i => Work.part (p i) (y i)) z hn hm hb (fun _ _ => rfl)
  have active := Direct.duplicate (A := fun i => (z i).active) (h.mask c)
  have hd := h.size.put.append (((Num.const Γ 2).mul hn).put.append
    (((Num.const Γ 2).mul hm).put.append ((Num.const Γ 2).put.append (ps.append active))))
  exact hd.append (h.paired c a)

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
