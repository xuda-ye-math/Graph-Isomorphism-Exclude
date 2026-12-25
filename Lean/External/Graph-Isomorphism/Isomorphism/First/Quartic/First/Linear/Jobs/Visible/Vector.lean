module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Dispatch
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Run

@[expose] public section

/-!
# A gate for all vector-valued requests

The same program is used on the three vector sources. The two other
tags keep their old handlers. Zero calls do not generate any visits or
outside requests. In the nonzero case both lists agree exactly with the
lists produced by the continuation.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Visible

open GI.RAM GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

def guarded (m : ℕ) (code : Kind → Block) : Kind → Block
  | .vector => Jobs.Transport.gate.program m (code .vector)
  | .chart => code .chart
  | .attachment => code .attachment

variable {P : Plan R t e hd k} {f : R.ShortAnswers t.rules} {m : ℕ}
    {z : (extraJobs R t e hd k).Job} {code : Kind → Block} {A : Step P z}
    {fee : ℕ}

theorem Runs.mono {limit : ℕ} (run : Runs P f m z code A fee) (h : fee ≤ limit) :
    Runs P f m z code A limit := by
  obtain ⟨l,n,ok,le,hv,hr⟩ := run
  exact ⟨l,n,ok,le.trans h,hv,hr⟩

theorem ready (q : Jobs.Transport.Query)
    (kind : (packetAt z).kind = .vector) (word : (packetAt z).word = q.word)
    (hz : q.trivial)
    (reply : (packetAt z).output (A.body.run f) = q.trivialReply)
    (visits : A.visits f = []) (calls : A.body.requests f = [])
    (price : Jobs.Transport.gate.work q + 5 ≤ fee) :
    Runs P f m z (guarded m code) A fee := by
  have step := Jobs.Transport.gate.zero (m := m) (d := d)
    (visibleWire R t e hd k) P f (.inr z) (code .vector) q hz
  refine ⟨[],1 + Jobs.Transport.gate.work q + (1 + (1 + 1 + 1)),?_,
    by omega,visits.symm,calls.symm⟩
  rw [kind,word,reply]
  exact step

theorem resume (q : Jobs.Transport.Query)
    (kind : (packetAt z).kind = .vector) (word : (packetAt z).word = q.word)
    (hz : ¬q.trivial) {localFee : ℕ} (run : Runs P f m z code A localFee)
    (price : Jobs.Transport.gate.work q + 4 + localFee ≤ fee) :
    Runs P f m z (guarded m code) A fee := by
  obtain ⟨l,n,body,hn,hv,hr⟩ := run
  rw [kind,word] at body
  refine ⟨l,1 + Jobs.Transport.gate.work q + (1 + (1 + 1 + n)),?_,by omega,hv,hr⟩
  rw [kind,word]
  exact Jobs.Transport.gate.nonzero (visibleWire R t e hd k) P f (.inr z)
    (code .vector) q hz body

theorem other (hk : (packetAt z).kind ≠ .vector) (run : Runs P f m z code A fee) :
    Runs P f m z (guarded m code) A fee := by
  have eq : guarded m code (packetAt z).kind = code (packetAt z).kind := by
    cases h : (packetAt z).kind
    · contradiction
    · rfl
    · rfl
  unfold Runs at *
  simp only [eq]
  exact run

end GI.Quartic.Large.Linear.Jobs.Visible
