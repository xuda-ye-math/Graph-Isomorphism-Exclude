module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Support

@[expose] public section

/-! # Computing the active letters by two majority tests -/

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
open GI.RAM.First.Affine.Single
open GI.Tables.Label.Decode
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

variable (c : ∀ i, Work.Chart (p i) (y i))

theorem triple (k : ∀ i, (Work.seed (p i) (y i)).Index)
    (a b d : ∀ i, Fin (c i).m)
    (hk : Num Γ (fun i => (k i).val)) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val)) (hd : Num Γ (fun i => (d i).val)) :
    Num Γ (fun i => bit (GI.Simple.Support.triple
      (Label.Marks.piece ((c i).support (p i) (y i)) (k i)) (a i) (b i) (d i))) := by
  let l := fun i => Marks.cycle (a i) (b i) (d i)
  have g := h.lift c l (cycle_table a b d (h.chart c).1 ha hb hd)
  have f := h.fixes k hk (fun i => (c i).lift (p i) (y i) (l i)) g
  apply (bit_and (Marks.distinct_num a b d ha hb hd) f).congr
  intro i
  exact congrArg bit (propext ((Marks.triple_iff _ _ _ _ _).trans
    (and_congr_right fun _ => (c i).member (p i) (y i) (k i) (l i))).symm)

theorem mask : Word Γ (fun i => List.ofFn fun a =>
    decide (a ∈ Label.Marks.marked ((c i).support (p i) (y i)))) := by
  apply Direct.Mask.marked (fun i => (c i).support (p i) (y i)) h.seeded.count (h.chart c).1
  intro β Δ e inc
  exact (h.pull inc).triple (fun j => c (e j))

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
