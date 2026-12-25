module

public import Isomorphism.First.Quartic.Ordinary.Regular.Rows
public import GIReduce.Bound.Layers.Encoding
public import GIMachine.Graph.Rooted.Formula.Assign

@[expose] public section

/-!
# Visible data of a single ordinary stage

The stage index is a static choice in the controller. The frame and
its root measure remain on the wire. Exactness of the top quotient is
a proof for this instance and is never supplied as a register.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

structure Input where
  d : ℕ
  hd : 5 ≤ d
  j : Internal d
  F : Frame j
  ht : F.Exact
  m : ℕ

namespace Input

variable (x : Input)

def stage : (b : Bool) → x.F.Stage b
  | false => x.F.earlyStage x.ht
  | true => x.F.lateStage x.ht

def source := Codec.nat.put x.m ++ packet x.F

def pair (w : GeneratorCoset (x.j.cover.group × x.j.cover.group)) :=
  (Rows.code x.j.degree).put (Rows.value x.j.cover.group.subtype w)

def answer (z : PairedAnswer x.j) :=
  (Rows.code x.j.degree).option.put (z.map (Rows.value x.j.cover.group.subtype))

def packed (z : GeneratorCoset x.F.Fiber) := x.pair (z.project x.F.Fiber.subtype)

def double (z : GeneratorCoset x.F.Fiber) : Input :=
  ⟨x.d,x.hd,x.F.originalPair z,x.F.originalFrame z,x.F.original_top x.ht z,x.m⟩

end Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Input}

structure Given (Γ : Formula.Context α) (x : α → Input) : Prop where
  degree : Num Γ (fun i => (x i).d)
  measure : Num Γ (fun i => (x i).m)
  frame : Word Γ (fun i => packet (x i).F)

theorem Given.reindex (h : Given Γ x) (f : β → α) :
    Given (Γ.reindex f) (fun i => x (f i)) :=
  ⟨h.degree.reindex f,h.measure.reindex f,h.frame.reindex f⟩

theorem Given.source (h : Given Γ x) : Word Γ (fun i => (x i).source) :=
  h.measure.put.append h.frame

end GI.Quartic.OrdinaryRAM.Regular.Layers
