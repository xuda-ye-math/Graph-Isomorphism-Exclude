module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Denominator

@[expose] public section

/-!
# Principal chart base and request fields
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

variable (s : Source) (b : s.Probe)

abbrev Request := s.task.PrincipalRequest s.x.F s.q.inside s.active
abbrev readout := (s.task.top s.x.F).range.subtype

def header := Codec.nat.put s.a.j.measure ++
  Codec.nat.list.put [s.width,s.x.F.degree,s.gamma.length]

def chartBase :=
  Jobs.chartBase (s.direct b) (s.layout b) s.basis s.readout s.a.j.measure s.gamma.length

def chartWord (r : s.Request) :=
  Jobs.chartWord (s.direct b) (s.layout b) s.basis s.readout s.a.j.measure s.gamma.length r

def requestWord (r : s.Request) := (Jobs.requestCodec s.width).put
  (r.first.map s.Cover.subtype,r.second.project s.Cover.subtype)

theorem word_eq (r : s.Request) :
    s.chartBase b ++ s.requestWord r = s.chartWord b r := by
  have h₁ : (s.direct b).view.ρ.toPerm = s.Cover.subtype :=
    s.task.principal_view s.x.F s.q.inside s.active s.x.exact b
  rw [chartWord,Jobs.chartWord,h₁]
  rfl

theorem reply_eq (y : GI.Tables.Answer s.Cover) :
    Jobs.chartReply (s.direct b) y = Jobs.response s.Cover.subtype y := by
  have h₁ : (s.direct b).view.ρ.toPerm = s.Cover.subtype :=
    s.task.principal_view s.x.F s.q.inside s.active s.x.exact b
  rw [Jobs.chartReply,h₁]

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem header : Word Γ (fun i => (u i).header) := by
  have hs := ((Num.const Γ 3).put.append
    (h.width.put.append (h.degree.put.append (h.gammaCount.put.append (Word.const Γ [])))))
  exact h.measure.put.append hs

variable (b : ∀ i, (u i).Probe)
    (hb : Word Γ (fun i => Jobs.response (u i).overKernel (b i)))

include hb

theorem chartBase : Word Γ (fun i => (u i).chartBase (b i)) :=
  ((((h.header.append (h.headerSlots b)).append (h.owners b)).append
    (h.generatorRows b)).append (h.roots b)).append (h.invisible b hb)

theorem chartWord (r : ∀ i, (u i).Request)
    (hr : Word Γ (fun i => (u i).requestWord (r i))) :
    Word Γ (fun i => (u i).chartWord (b i) (r i)) :=
  ((h.chartBase b hb).append hr).congr fun i => (u i).word_eq (b i) (r i)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
