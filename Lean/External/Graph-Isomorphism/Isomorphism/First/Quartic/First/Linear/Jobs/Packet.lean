module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Chart
public import Isomorphism.First.Quartic.First.Linear.Jobs.Attachment

@[expose] public section

/-!
# Three disjoint local formats for auxiliary jobs

The first bit selects vector transport. The second, when present,
separates the two kinds of preliminary computation. Replies require no
tag because the waiting parent already knows the current permutation
cover.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic GI.Tasks

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

open GI.Vector.Homogeneous GI.Abelian.Preliminary

inductive Kind where
  | vector
  | chart
  | attachment

def tag : Kind → Bits → Bits
  | .vector, b => false :: b
  | .chart, b => true :: false :: b
  | .attachment, b => true :: true :: b

theorem tag_eq (x y : Kind) (s t : Bits) :
    tag x s = tag y t ↔ x = y ∧ s = t := by
  cases x <;> cases y <;> simp [tag]

structure Packet (α : Type) where
  kind : Kind
  word : Bits
  output : α → Bits
  faithful : Function.Injective output

def Packet.input {α : Type} (a : Packet α) := tag a.kind a.word

def vectorPacket {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v)
    (measure : ℕ) (x y : N.V) : Packet N.Raw :=
  ⟨.vector,vectorWord N A measure x y,vectorReply N,vectorReply_injective N⟩

def chartPacket {H Q I : Type} [Group H] [Group Q] [DecidableEq I] {n s : ℕ}
    (C : Cover.Chart H Q I n) (L : C.Layout) (B : List H) (top : Q →* Perm s)
    (measure copies : ℕ) (r : GI.Abelian.Preliminary.Request H) : Packet r.Reply :=
  ⟨.chart,chartWord C L B top measure copies r,chartReply C,chartReply_injective C⟩

def childPacket (a : Child R t e) : Packet a.frame.Raw :=
  vectorPacket a.frame a.problem j.measure a.pair.source a.pair.target

def attachmentPacket (a : FullAttachment R t e) : Packet a.parent.frame.Raw :=
  ⟨.attachment,attachmentWord a,vectorReply a.parent.frame,vectorReply_injective _⟩

end GI.Quartic.Large.Linear.Jobs
