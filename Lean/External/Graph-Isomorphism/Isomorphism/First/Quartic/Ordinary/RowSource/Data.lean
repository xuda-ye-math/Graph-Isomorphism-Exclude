module

public import Isomorphism.First.Quartic.Ordinary.Layers.Data
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Visible input of an ordinary row comparison

The early and late machines differ only in the chosen slice. The
coset may be an arbitrary raw answer. Its wire contains the two
representatives and the list of pairs in the supplied order.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

structure Instance (b : Bool) where
  d : ℕ
  hd : 5 ≤ d
  v : Internal d
  F : Frame v
  he : F.Exact
  w : GeneratorCoset (v.cover.group × v.cover.group)
  measure : ℕ

namespace Instance

variable {b : Bool} (x : Instance b)

def layer : Layers.Input := ⟨x.d,x.hd,x.v,x.F,x.he,x.measure⟩

abbrev s : x.F.Stage b := x.layer.stage b

abbrev source := x.s.source x.w

abbrev act : x.s.G x.w →* Perm x.v.degree := x.v.cover.group.subtype.comp x.source.D.subtype

def wire := input x.measure x.w x.F

end Instance

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}

structure Data (Γ : Formula.Context α) (x : α → Instance b) : Prop where
  parameter : Num Γ (fun i => (x i).d)
  degree : Num Γ (fun i => (x i).v.degree)
  measure : Num Γ (fun i => (x i).measure)
  packet : Word Γ (fun i => OrdinaryRAM.packet (x i).F)
  slice : PermList Γ (fun i => (x i).s.slice.gens.map (x i).v.cover.group.subtype)
  source : PermList Γ (fun i => (x i).source.generators.map (x i).v.cover.group.subtype)
  left : PermList Γ (fun i => ((x i).s.left (x i).w).generators.map (x i).act)
  right : PermList Γ (fun i => ((x i).s.right (x i).w).generators.map (x i).act)
  offset : Scan.Table Γ (fun i => (x i).act ((x i).s.offset (x i).w).val)

theorem Data.given (h : Data Γ x) : Layers.Given Γ (fun i => (x i).layer) :=
  ⟨h.parameter,h.measure,h.packet⟩

theorem Data.reindex {β : Type} (h : Data Γ x) (e : β → α) :
    Data (Γ.reindex e) (fun j => x (e j)) :=
  ⟨h.parameter.reindex e,h.degree.reindex e,h.measure.reindex e,h.packet.reindex e,
    h.slice.reindex e,h.source.reindex e,h.left.reindex e,h.right.reindex e,Word.reindex h.offset e⟩

end GI.Quartic.OrdinaryRAM.Regular.Rows
