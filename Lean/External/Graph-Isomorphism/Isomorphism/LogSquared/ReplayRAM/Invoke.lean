module

public import Isomorphism.LogSquared.ReplayRAM.Block

@[expose] public section

/-! # A charged local call leaves the outer trace unchanged -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Gate

variable {ok : Trace → Prop} {k : ℕ} (G : Gate ok k) (c : Program)

variable {x : Trace} {n t : ℕ} {p l : List Event} {z q r : Bits}

theorem continued (hx : ok x) (supply : Service k c x n)
    (h : p ++ ⟨true,q,r⟩ :: l = x.events)
    (h' : p ++ [⟨true,q,r⟩] ++ l = x.events)
    (w : G.Wait c x (p ++ [⟨true,q,r⟩]) l z n) :
    G.Wait c x p (⟨true,q,r⟩ :: l) z n := by
  intro s hs hc
  have hv := supply q r (by rw [← h]; simp)
  have a := suspend hs hc (x.saved p) hv
  have b := G.add x p l ⟨true,q,r⟩ h s hs hc
  have d := G.step x hx _ _ h' s hs hc
  have hit : Test.eval (s.set 0 (x.signal p (⟨true,q,r⟩ :: l))) (.top 0) = true := by
    simp [Test.eval,Trace.signal]
  apply (RunsTo.loop_step hit (a.seq (b.seq d)) (w s hs hc)).mono
  have bound := x.storage h
  rw [List.length_cons,Nat.succ_mul l.length]
  unfold rate readCost addCost
  omega

theorem leave (h : x.signal p l = false :: z) : G.Wait c x p l z n := by
  intro s _ _
  rw [h]
  exact (Executes.loop_stop (by simp [Test.eval])).within.mono (by omega)

end Gate

end GI.LogSquared.Replay
end
