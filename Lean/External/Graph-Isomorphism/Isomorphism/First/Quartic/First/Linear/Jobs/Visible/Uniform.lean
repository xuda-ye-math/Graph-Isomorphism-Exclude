module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Dialogue
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Bounded

@[expose] public section

/-!
# Accounting for each compiled auxiliary block

A bound for the actual input and transcript can be used independently
of the implementation. The integer coefficients in the compiled
routine are fixed before the invocation.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.Visible

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.RAM GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    {P : Plan R t e hd k} {f : R.ShortAnswers t.rules} {z : (extraJobs R t e hd k).Job}
    {A : Step P z} {m : ℕ} {code : Kind → Block} {ok : Layers.Source → Prop} {r : Routine}

def Within (P : Plan R t e hd k) (f : R.ShortAnswers t.rules) (z : (extraJobs R t e hd k).Job)
    (A : Step P z) (M : ℕ) : Prop :=
  ∀ l, Trace P f z A l → (source P f z A l).wideSize ≤ M

theorem Runs.increase {u v : ℕ} (h : Runs P f m z code A u) (hu : u ≤ v) :
    Runs P f m z code A v := by
  obtain ⟨l,n,step,pay,visits,requests⟩ := h
  exact ⟨l,n,step,pay.trans hu,visits,requests⟩

theorem Compiled.run {C b N : ℕ}
    (compiled : Compiled ok m r) (shown : Displays P f z A ok)
    (block : code (packetAt z).kind = r.code)
    (bound : Within P f z A (C*N^b)) :
    Runs P f m z code A ((r.rescale C b).fee N) := by
  obtain ⟨l,trace,good⟩ := shown
  exact (compiled P f z A l trace good code block).increase (r.rescale_bound (bound l trace))

end GI.Quartic.Large.Linear.Jobs.Visible

