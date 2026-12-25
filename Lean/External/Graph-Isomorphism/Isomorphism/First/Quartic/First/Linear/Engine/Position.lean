module

public import Isomorphism.First.Quartic.First.Linear.Engine.Choice
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# The inputs and outputs of one chain step

The forward program keeps the next generator list and discards the
paired computation. The reverse program can recompute a position by
index and keep only its updated answer. This joint interface permits
both executions to use one proof of the branch tests.
-/

namespace GI.Quartic.Large.Linear.Engine

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.Faithful

def Position (phase : Phase) := Σ x : Sample, Σ T : x.Slice, Cursor x.t (x.threshold phase) T × x.t.Pairs

namespace Position

variable {phase : Phase}

def make (x : Sample) (T : x.Slice) (q : Cursor x.t (x.threshold phase) T) (z : x.t.Pairs) : Position phase :=
  ⟨x,T,q,z⟩

abbrev x (p : Position phase) := p.1
abbrev target (p : Position phase) := p.2.1
abbrev q (p : Position phase) := p.2.2.1
abbrev z (p : Position phase) := p.2.2.2
abbrev here (p : Position phase) := p.q.here
abbrev next (p : Position phase) := p.q.next.here
abbrev after (p : Position phase) := p.q.retreat p.z

variable {α β : Type} {Γ : Context α} {p : α → Position phase}

structure Ready (Γ : Context α) (p : α → Position phase) : Prop where
  sample : Given Γ (fun i => (p i).x) phase
  here : At Γ (fun i => (p i).x) (fun i => (p i).here)
  target : At Γ (fun i => (p i).x) (fun i => (p i).target)
  reply : AtPairs Γ (fun i => (p i).x) (fun i => (p i).z)
  built : ∀ i, (p i).q.Built
  agrees : ∀ i a, (p i).z.answer = some a → (p i).x.t.agrees (p i).next a

structure Output (Γ : Context α) (p : α → Position phase) : Prop where
  layer : At Γ (fun i => (p i).x) (fun i => (p i).next)
  reply : AtPairs Γ (fun i => (p i).x) (fun i => (p i).after)

theorem Ready.pull (h : Ready Γ p) (f : β → α) :
    Ready (Γ.reindex f) (fun i => p (f i)) :=
  ⟨h.sample.reindex f,Word.reindex h.here f,Word.reindex h.target f,Word.reindex h.reply f,
    fun i => h.built (f i),fun i => h.agrees (f i)⟩

theorem branch {P : α → Prop} (h : Num Γ (fun i => bit (P i)))
    (yes : Output (Γ.reindex (@Subtype.val α P)) (fun i => p i.val))
    (no : Output (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun i => p i.val)) :
    Output Γ p :=
  ⟨cases_word h yes.layer no.layer,cases_word h yes.reply no.reply⟩

theorem idle (h : Ready Γ p) (hi : ∀ i, (p i).q.idle) : Output Γ p := by
  constructor
  · exact Word.congr h.here fun i => congrArg (p i).x.layer (hi i).1.symm
  · exact Word.congr h.reply fun i => congrArg (p i).x.pairs ((hi i).2 _).symm

theorem advance {U : ∀ i, (p i).x.Slice} {z : ∀ i, (p i).x.t.Pairs}
    (hu : At Γ (fun i => (p i).x) U) (hz : AtPairs Γ (fun i => (p i).x) z)
    (hl : ∀ i, (p i).next = U i) (hr : ∀ i, (p i).after = z i) : Output Γ p :=
  ⟨Word.congr hu fun i => congrArg (p i).x.layer (hl i).symm,
    Word.congr hz fun i => congrArg (p i).x.pairs (hr i).symm⟩

end Position
end GI.Quartic.Large.Linear.Engine
