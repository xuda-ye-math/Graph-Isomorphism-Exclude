module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Job

@[expose] public section

/-!
# Data passed between the three chart stages

In the unselected case both input cosets are used directly. In the
selected case the first return is filtered in the original right
coset. The second return is filtered in the resulting coset before
alignment with the original left side.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Setting

variable (x : Setting)

abbrev left := firstCopy x.r
abbrev right := x.r.second
abbrev simple : Test x.H := ⟨x.left,x.right⟩
abbrev factors := x.C.computed.action x.C
abbrev centers := x.C.computed.centers x.C
abbrev linked := Cover.linked x.r x.C.top x.M x.C.clip x.factors x.C.residual
  x.centers x.C.view x.C.rows
abbrev candidate (r : Option (GeneratorCoset x.H)) :=
  Cover.filter x.factors x.right x.X.cover x.C.view.faithful r
abbrev compare (b : GeneratorCoset x.H) := Cover.question x.C.residual x.left b
abbrev finish := x.linked.finish x.left

theorem coset_eq (b : GeneratorCoset x.H) : coset x.X.cover b = coset x.H.subtype b :=
  congrArg (fun f : x.H →* Perm x.n => coset f b) x.action

theorem pairs_eq (b : Option (GeneratorCoset (x.H × x.H))) :
    reply (Wreath.square x.X.cover) b = reply (Wreath.square x.H.subtype) b :=
  congrArg (fun f : x.H →* Perm x.n => reply (Wreath.square f) b) x.action

end Setting

namespace Given

variable {α β : Type} {Γ : Context α} {x : α → Setting} (h : Given Γ x)
include h

theorem first : Word Γ (fun i => coset (x i).X.cover (x i).left) := by
  apply (h.data.first.append (Scan.Table.identity h.data.degree)).congr
  intro i
  simp only [coset,Setting.left,firstCopy,GeneratorCoset.project,Payload.cosetCodec,
    Codec.via,Codec.pair]
  erw [map_one (x i).X.cover]
  rfl

theorem left : Word Γ (fun i => coset (x i).H.subtype (x i).left) :=
  h.first.congr (fun i => (x i).coset_eq _)

theorem right : Word Γ (fun i => coset (x i).H.subtype (x i).right) :=
  h.data.second.congr (fun i => (x i).coset_eq _)

variable (hs : ∀ i, (x i).C.selected = true)

theorem candidate (a : ∀ i, Option (GeneratorCoset (x i).H))
    (ha : Word Γ (fun i => reply (x i).H.subtype (a i)))
    (hs : ∀ i, (x i).C.selected = true) :
    Word Γ (fun i => reply (x i).H.subtype ((x i).candidate (a i))) := by
  have hw := Replies.filter (fun i => (x i).X.cover) (fun i => (x i).C.view.faithful)
    h.data.degree (fun i => (x i).factors) (fun i => (x i).right)
    (h.control hs).action h.data.second a (ha.congr (fun i => ((x i).reply_eq (a i)).symm))
  exact hw.congr (fun i => (x i).reply_eq _)

include hs

theorem compare_left (b : ∀ i, GeneratorCoset (x i).H) :
    Word Γ (fun i => coset (x i).H.subtype ((x i).compare (b i)).left) :=
  Replies.saturate (fun i => (x i).H.subtype) h.data.degree
    (fun i => (x i).C.residual) (fun i => (x i).left) (h.residual hs) h.left

theorem compare_right (b : ∀ i, GeneratorCoset (x i).H)
    (hb : Word Γ (fun i => coset (x i).H.subtype (b i))) :
    Word Γ (fun i => coset (x i).H.subtype ((x i).compare (b i)).right) :=
  Replies.saturate (fun i => (x i).H.subtype) h.data.degree
    (fun i => (x i).C.residual) b (h.residual hs) hb

theorem finish (b : ∀ i, GeneratorCoset (x i).H)
    (hb : Word Γ (fun i => coset (x i).H.subtype (b i)))
    (r : ∀ i, Option (GeneratorCoset (x i).H))
    (hr : Word Γ (fun i => reply (x i).H.subtype (r i))) :
    Word Γ (fun i => reply (Wreath.square (x i).H.subtype) ((x i).finish (b i) (r i))) := by
  have ht := h.control hs
  have hw := Replies.filter (fun i => (x i).X.cover) (fun i => (x i).C.view.faithful)
    h.data.degree (fun i => (x i).C.residual) b ht.residual
    (hb.congr (fun i => ((x i).coset_eq (b i)).symm)) r
    (hr.congr (fun i => ((x i).reply_eq (r i)).symm))
  have hp := Replies.align (fun i => (x i).X.cover) (fun i => (x i).C.view.faithful)
    h.data.degree (fun i => (x i).centers) (fun i => (x i).left) ht.centers h.first _ hw
  exact hp.congr (fun i => (x i).pairs_eq _)

end Given
end GI.Quartic.Large.Linear.Jobs.ChartRAM

