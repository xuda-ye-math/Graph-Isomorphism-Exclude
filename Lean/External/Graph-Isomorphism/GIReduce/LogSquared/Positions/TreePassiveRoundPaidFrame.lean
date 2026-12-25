module

public import GIReduce.LogSquared.Positions.TreePassiveRoundIssuedProof

@[expose] public section

/-!
# Construct the recorded census of a whole frame from its executed log
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable (K : PanelKit p) (ht : 0 < t)
    (go : RoundSolver (panelEncoding p ℓ) (pairRate 1) t W (j+1))
    (m : History p ℓ t W (j+1))

def frameHistory : History p ℓ t W j := by
  intro Y _ _ z v hs _ s r _ a
  let _ : Group.IsSolvable v.envelope.image := hs
  let inputs : Inputs p Y z v.envelope := K.inputs ht go v.envelope
  let x := frameRun K.main inputs v v.start (fun hp => ⟨s hp,⟨r⟩⟩)
  exact x.log.events.flatMap (Event.dims (issuedAt ht go m K a 0))

theorem frame_history_paid (ih : m.Paid K.main k) :
    History.Paid K.main (k+1) (frameHistory K ht go m) := by
  intro Y _ _ z v hs U s r h8 a b d E q hp radius hw hr hq hc
  let _ : Group.IsSolvable v.envelope.image := hs
  let inputs : Inputs p Y z v.envelope := K.inputs ht go v.envelope
  let code : 0 < v.d → inputs.State v := fun h => ⟨s h,⟨r⟩⟩
  let x := frameRun K.main inputs v v.start code
  let N : Changes p Y z := issuedAt ht go m K a q
  have he : frameHistory K ht go m v hs U s r h8 a =
      x.log.events.flatMap (Event.dims N) := by
    exact congrArg (fun f => x.log.events.flatMap f)
      (funext (event_dims_eq ht go m K a q))
  change Recorded K.main E (k+1) ⟨q,v.weight 0,frameHistory K ht go m v hs U s r h8 a⟩
  rw [he]
  have hvalid : ∀ e ∈ x.log.events, e.validGap (Reached K ℓ t W j a b) :=
    frame_support K ht go v.envelope v v.start r s radius hw
  have hx := fun e he => event_bounds ht go m K e (hvalid e he) ih hr hc
  obtain ⟨T,f,hf⟩ := frameRun_spec K.main inputs v v.start code
  exact Recorded.tree v.start f x hf (tuned_panel v (s hp)) hq N
    (fun e he => (hx e he).1) (fun e he => (hx e he).2.1) (fun e he => (hx e he).2.2)

end Passive

end Mixed
end GI.LogSquared.Positions
end

