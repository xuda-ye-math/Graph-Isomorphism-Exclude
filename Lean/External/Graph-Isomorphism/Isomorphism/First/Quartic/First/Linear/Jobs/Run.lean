module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Wire
public import Isomorphism.First.Quartic.First.Linear.Jobs.Switch

@[expose] public section

/-!
# Installing one auxiliary action into the recursive program

The operational specification refers to one action, its local visits
and its external requests. The surrounding well-founded program enters
only through its child callbacks, and the two bit tests preserve both
lists exactly, with multiplicities.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

open GI.RAM GI.Quartic.OrdinaryRAM
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

abbrev family (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  Mixed.family R e (extraJobs R t e hd k)

abbrev Plan (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  (family R t e hd k).Program (fun z : R.Request t.rules => z.val.Reply)

variable (P : Plan R t e hd k) (f : R.ShortAnswers t.rules) (m : ℕ)
    (z : (extraJobs R t e hd k).Job) (code : Kind → Block)

abbrev Step :=
  GI.Tasks.Branch.Action (P.recall (.inr z)) (GI.Faithful.Ordinary.Frame.Enumeration.work t j) (Quartic.calls t j)

def Runs (A : Step P z) (fee : ℕ) : Prop :=
  let W := mixedWire R t e hd k
  let a := packetAt z
  ∃ (l : List (Wire.Label (family R t e hd k) (R.Request t.rules) (.inr z))) (n : ℕ),
    Eval (W.channel P f (.inr z) m d) (code a.kind)
      (OrdinaryRAM.slot a.word) (OrdinaryRAM.slot (a.output (A.body.run f))) l n ∧
    n ≤ fee ∧ l.filterMap Sum.getLeft? = A.visits f ∧
    l.flatMap (Wire.requests P f (.inr z)) = A.body.requests f

theorem install (A : Step P z)
    (body : P.expand (.inr z) (P.recall (.inr z)) = A.body)
    (visits : P.visits (.inr z) (P.recall (.inr z)) f = A.visits f)
    (C b N : ℕ) (hn : 1 ≤ N) (hr : Runs P f m z code A (C * N ^ b)) :
    (mixedWire R t e hd k).Local P f (.inr z) m d (switch code)
      ((auxWire R t e hd k).input z) ((6+C) * N ^ b) := by
  have h : (mixedWire R t e hd k).Local P f (.inr z) m d
      (code (packetAt z).kind) (packetAt z).word (C * N ^ b) := by
    unfold Wire.Local Wire.result GI.Tasks.Branch.Program.trace
    erw [P.unfold_execute (.inr z),body,visits]
    exact hr
  obtain ⟨l,n,hc,hn',ht,he⟩ :=
    switch_run _ _ _ _ code (packetAt z).kind h
  refine ⟨l,n,hc,hn'.trans ?_,ht,he⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hn)) _

end GI.Quartic.Large.Linear.Jobs
