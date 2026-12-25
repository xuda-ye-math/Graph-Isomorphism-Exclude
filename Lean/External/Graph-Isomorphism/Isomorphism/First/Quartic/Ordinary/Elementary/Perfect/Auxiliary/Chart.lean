module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.GeneratorRows

@[expose] public section

/-!
# The preliminary chart word on the physical channel

All fields in the chart base are independent of the answers.
The normalized request carries the only variable part. Its first
coordinate lists generators and its second is an explicit coset.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

variable (u : Source)

def chartHeader := Codec.nat.put u.s.a.j.measure ++
  Codec.nat.list.put [u.dim,u.s.x.F.degree,u.s.gamma.length]

def chartBase :=
  Jobs.chartBase u.direct u.layout u.basis u.readout u.s.a.j.measure u.s.gamma.length

def chartWord (r : u.Request) :=
  Jobs.chartWord u.direct u.layout u.basis u.readout u.s.a.j.measure u.s.gamma.length r

theorem word_eq (r : u.Request) :
    u.chartBase ++ u.requestWord r = u.chartWord r := by
  rw [chartWord,Jobs.chartWord,u.displayed]
  rfl

theorem reply_eq (y : u.ChartAnswer) :
    Jobs.chartReply u.direct y = Jobs.response u.Cover.subtype y := by
  rw [Jobs.chartReply,u.displayed]

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

theorem chartHeader : Word Γ (fun i => (u i).chartHeader) := by
  have hs := ((Num.const Γ 3).put.append ((h.chartDegree hw).put.append
    (h.basic.degree.put.append (h.basic.gammaCount.put.append (Word.const Γ [])))))
  exact h.basic.measure.put.append hs

theorem chartBase : Word Γ (fun i => (u i).chartBase) :=
  (((((h.chartHeader hw).append h.headerSlots).append (h.owners hw)).append
    (h.generatorRows hw)).append (h.roots hw)).append (PermList.empty _)

theorem chartWord (r : ∀ i, (u i).Request)
    (hr : Word Γ (fun i => (u i).requestWord (r i))) :
    Word Γ (fun i => (u i).chartWord (r i)) :=
  ((h.chartBase hw).append hr).congr fun i => (u i).word_eq (r i)

variable (v : ∀ i, (u i).ChartCoset)
    (hv : Word Γ (fun i => ShortRead.Pullback.coset (u i).Cover.subtype (v i)))
include hv

theorem preliminary :
    Word Γ (fun i => (u i).chartWord ((u i).normalized (v i))) :=
  h.chartWord hw _ (h.normalized hw v hv)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
