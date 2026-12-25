module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Visit

@[expose] public section

/-! # Computing the same upper orbit partition at both entry points -/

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

open GI.Graph.FirstPlans.Frame.Layers (legend header alignInput alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
namespace Work
variable (z : Problem) (t : Request z)

abbrev base : RelativeCascade.Row z.x :=
  ⟨t.B,t.U,t.factor,t.n,t.source⟩

abbrev right := t.layer.action.act t.a t.u
abbrev pair := bundle z.x.D.base t.p t.a (right z t) t.c
abbrev raw := First.Blocks.raw z.x.D.base t.p t.a t.c t.u
abbrev aligned := Tables.Fixed.Joint.Builder.aligned t.toJob

theorem out (h : RelativeCascade.Selected z.x.D.base t.layer.action t.a t.u) :
    (pair z t).output = true :: (raw z t).encode := by
  obtain ⟨c,hc,hr⟩ := h
  rw [pair,output_wire,alignOutput,right,hc]
  simp only [hr]
  rfl

end Work

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem seen : RelativeCascade.Seen Γ (fun i => Work.base (p i) (y i)) :=
  ⟨RelativeCascade.original (fun i => (y i).source) (fun i => (y i).c) h.source,
    Restrict.rows_num (t := fun i => packet (p i).x.D.base (y i).source (y i).c) h.source,
    h.high,Restrict.columns_word (t := fun i =>
      packet (p i).x.D.base (y i).source (y i).c) h.source⟩

theorem labels : Word Γ (fun i => legend (y i).p) := by
  let n := fun i => (y i).n
  have v := (h.seen.liftFin n).parent Sigma.snd (Num.finIndex Γ n)
  exact h.seen.parents.put.append (Word.vector h.seen.rows
    (f := fun i j => ((y i).p.parent j).val) v)

theorem right : Num Γ (fun i => (Work.right (p i) (y i)).val) :=
  (((h.seen.permutation (fun i => (y i).u) h.shift).inv h.seen.parents).apply
    (j := fun i => (y i).a) h.row).congr (fun i =>
      congrArg Fin.val ((y i).layer.action.inv_toPerm_apply (y i).u (y i).a))

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
