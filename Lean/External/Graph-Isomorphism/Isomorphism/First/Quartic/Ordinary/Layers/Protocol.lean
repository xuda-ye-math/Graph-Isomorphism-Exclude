module

public import Isomorphism.First.Quartic.Ordinary.Layers.Data
public import Isomorphism.First.Quartic.Ordinary.Layers.Options

@[expose] public section

/-!
# The observable operations of a perfect stage

At both heights the row question is a physical call. Its two upper
questions can instead be implemented by other stages. The second
question is required only after a successful row answer.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

namespace Input

variable (x : Input)

abbrev Pair := GeneratorCoset (x.j.cover.group × x.j.cover.group)
abbrev Twin (b : Bool) (w : x.Pair) := GeneratorCoset ((x.stage b).G w × (x.stage b).G w)
abbrev Second (b : Bool) (w : x.Pair) (z : x.Twin b w) := (x.stage b).secondRequest w z

def row (b : Bool) (view : Bits) (w : x.Pair) :=
  (if b then Arm.late else Arm.early).wrap (Driver.frame view ++ x.pair w)

end Input

variable {α : Type} {Γ : Formula.Context α} {x : α → Input} {b : Bool}

theorem row_word {view : α → Bits} (h : Word Γ view) (b : Bool) (w : ∀ i, (x i).Pair)
    (hw : Word Γ (fun i => (x i).pair (w i))) :
    Word Γ (fun i => (x i).row b (view i) (w i)) := by
  have v := (Fields.frame_word h).append hw
  cases b
  · exact (Word.bit _ false).append ((Word.bit _ true).append v)
  · exact (Word.bit _ true).append ((Word.bit _ false).append v)

/-- The visible calculations for a stage, independently of its upper handlers. -/
structure Operations (P : Input → Prop) : Prop where
  empty : ∀ {α : Type} {Γ : Formula.Context α} {x : α → Input}, Given Γ x →
    (∀ i, P (x i)) → ∀ b : Bool,
    Num Γ (fun i => First.Image.bit ((x i).F.positionCount b = 0))
  correlation : ∀ {α : Type} {Γ : Formula.Context α} {x : α → Input}, Given Γ x →
    (∀ i, P (x i)) → ∀ (b : Bool) (y : ∀ i, GeneratorCoset (x i).j.cover.group),
    Word Γ (fun i => (x i).j.encodeReply (some (y i))) →
    Word Γ (fun i => (x i).pair (((x i).stage b).slice.correlation (y i)))
  skip : ∀ {α : Type} {Γ : Formula.Context α} {x : α → Input}, Given Γ x →
    (∀ i, P (x i)) → ∀ w : ∀ i, (x i).Pair,
    Word Γ (fun i => (x i).pair (w i)) →
    Word Γ (fun i => (x i).answer ((x i).F.skipPairs (w i)))
  pack : ∀ {α : Type} {Γ : Formula.Context α} {x : α → Input}, Given Γ x →
    (∀ i, P (x i)) → ∀ (b : Bool) (w : ∀ i, (x i).Pair) (z : ∀ i, (x i).Twin b (w i)),
    Word Γ (fun i => (x i).pair (w i)) →
    Word Γ (fun i => Rows.reply ((x i).stage b) (w i) (some (z i))) →
    Word Γ (fun i => (x i).packed (((x i).stage b).pack (w i) (z i)))
  output : ∀ {α : Type} {Γ : Formula.Context α} {x : α → Input}, Given Γ x →
    (∀ i, P (x i)) → ∀ (b : Bool) (w : ∀ i, (x i).Pair) (z : ∀ i, (x i).Twin b (w i)),
    Word Γ (fun i => (x i).pair (w i)) →
    Word Γ (fun i => Rows.reply ((x i).stage b) (w i) (some (z i))) →
    ∀ r : ∀ i, ((x i).Second b (w i) (z i)).Reply,
    Word Γ (fun i => ((x i).Second b (w i) (z i)).encodeReply (r i)) →
    Word Γ (fun i => (x i).answer (((x i).stage b).output (w i) (z i) (r i)))

structure Flow (x : Input) (b : Bool) where
  fee : ℕ
  service : ∀ q : (x.stage b).Job, q.Reply
  trace : (x.stage b).Job → Script
  view : Bits
  rows : ∀ w, trace (.rows w) = [(x.row b view w,Rows.reply (x.stage b) w (service (.rows w)))]

namespace Flow

variable {u : Input} (p : Flow u b)

abbrev path (q : (u.stage b).Dialogue) := q.requests p.service
abbrev calls (q : (u.stage b).Dialogue) := (p.path q).flatMap p.trace
abbrev result (q : (u.stage b).Dialogue) := u.answer (q.run p.service)
abbrev all := (u.stage b).solve p.fee

end Flow

def PlaysAt (Γ : Formula.Context α) {x : α → Input} (p : ∀ i, Flow (x i) b)
    (q : ∀ i, ((x i).stage b).Dialogue) :=
  Plays Γ (fun i => (p i).calls (q i)) (fun i => (p i).result (q i))

def Secondary (Γ : Formula.Context α) {x : α → Input} (p : ∀ i, Flow (x i) b)
    (q : ∀ i, ((x i).stage b).Dialogue) :=
  ∀ ⦃β : Type⦄ (f : β → α) (w : ∀ i, (x (f i)).Pair) (z : ∀ i, (x (f i)).Twin b (w i)),
    (∀ i, Stage.Job.paired (s := (x (f i)).stage b) (w i) (z i) ∈ (p (f i)).path (q (f i))) →
    Word (Γ.reindex f) (fun i => (x (f i)).packed (((x (f i)).stage b).pack (w i) (z i))) →
    Plays (Γ.reindex f) (fun i => (p (f i)).trace (.paired (w i) (z i)))
      (fun i => ((x (f i)).Second b (w i) (z i)).encodeReply
        ((p (f i)).service (.paired (w i) (z i))))

end GI.Quartic.OrdinaryRAM.Regular.Layers
