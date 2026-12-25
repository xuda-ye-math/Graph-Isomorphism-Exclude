module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Trace
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Extended
public import Isomorphism.First.Quartic.Ordinary.Layers.Event

@[expose] public section

/-!
# Compiling visible dialogues to actual auxiliary blocks

The source relates the visible packet to the returned word and
the prescribed log. Its wide input includes the two payable scales.
Compilation occurs once, before the degree, frame and run are fixed.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.Visible

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.RAM GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    (P : Plan R t e hd k) (f : R.ShortAnswers t.rules) (z : (extraJobs R t e hd k).Job)
    (A : Step P z)

def source (l : Layers.Script) : Layers.Source :=
  ⟨d,hd,(packetAt z).word,(packetAt z).output (A.body.run f),l⟩

def Displays (ok : Layers.Source → Prop) : Prop :=
  ∃ l, Trace P f z A l ∧ ok (source P f z A l)

def Compiled (ok : Layers.Source → Prop) (m : ℕ) (r : Routine) : Prop :=
  ∀ {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    (P : Plan R t e hd k) (f : R.ShortAnswers t.rules) (z : (extraJobs R t e hd k).Job)
    (A : Step P z) (l : Layers.Script), Trace P f z A l → ok (source P f z A l) →
    ∀ (code : Kind → Block), code (packetAt z).kind = r.code →
      Runs P f m z code A (r.fee (source P f z A l).wideSize)

theorem compile {ok : Layers.Source → Prop} (next : Layers.Source.NextWide ok) (m : ℕ) :
    ∃ r : Routine, Compiled ok m r := by
  obtain ⟨r,run⟩ := next.compile m
  refine ⟨r,?_⟩
  intro d e k j R t hd P f z A l trace good code eq
  let W := visibleWire R t e hd k
  obtain ⟨xs,word,hv,hr⟩ := trace
  obtain ⟨n,exec,pay⟩ := run _ good xs (W.ask (.inr z)) (W.reply P f (.inr z)) word.symm
  refine ⟨xs,n,?_,pay,hv,hr⟩
  rw [eq]
  exact exec

def Plays (ok : Layers.Source → Prop) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Layers.Source),
    (∀ i, ok (x i)) → Formula.Num Γ (fun i => (x i).d) →
    Formula.Num Γ (fun i => GI.Quartic.OrdinaryRAM.Timing.work (x i).d) → Formula.Word Γ (fun i => (x i).v) →
    Layers.Plays Γ (fun i => (x i).log) (fun i => (x i).answer)

theorem Plays.next {ok : Layers.Source → Prop} (h : Plays ok) : Layers.Source.NextWide ok := by
  intro α Γ x pre rem used split dd _ scale input tape
  exact (h x used dd scale input).next pre rem split tape

end GI.Quartic.Large.Linear.Jobs.Visible

