module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLeafTransfer

@[expose] public section

/-!
# Count both kinds of solvable terminal requests on the actual eight-round run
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
    (n : History p ℓ t W (j+1)) {d H : ℕ}

theorem dominate_frame (ih : History.Dominated k H m n) :
    History.Dominated (k+1) H (leafHistory K ht go m) (frameHistory K ht go n) := by
  intro Y _ _ z v hs U s r h8 a b d radius hw hr hM hc
  let _ : Group.IsSolvable v.envelope.image := hs
  let inputs : Inputs p Y z v.envelope := K.inputs ht go v.envelope
  let code : 0 < v.d → inputs.State v := fun h => ⟨s h,⟨r⟩⟩
  let x := frameRun K.main inputs v v.start code
  have hvalid : ∀ e ∈ x.log.events, e.validGap (Reached K ℓ t W j a b) :=
    frame_support K ht go v.envelope v v.start r s radius hw
  exact ratio_sum x.log.events (frame_ratio K.main inputs v v.start code) hM
    (fun e he => transfer_leaf K ht go m n ih e (hvalid e he) hr hc (q := 0))

def lastLeaves : History p ℓ t W 8 := by
  intro Y _ _ z v hs U _ _ _ _
  let _ : Group.IsSolvable v.envelope.image := hs
  exact (v.lastCalls v.envelope v.start U).map fun _ => v.d

def finalRate := (pairRate 1 * Named.orderRate)^8

def leaves : ∀ (k j : ℕ), j+k = 8 → History p ℓ t W j
  | 0, j, hj => by
      have he : j = 8 := by omega
      subst j
      exact lastLeaves
  | k+1, j, hj => leafHistory K ht
      (rounds K.main ht (K.engine ℓ) k (j+1) (by omega))
      (leaves k (j+1) (by omega))

theorem leaves_paid (k j : ℕ) (hj : j+k = 8) (hW : finalRate*W ≤ H) :
    History.Dominated k H (leaves (ℓ := ℓ) (W := W) K ht k j hj)
      (history K ht k j hj) := by
  induction k generalizing j with
  | zero =>
    have h : j = 8 := by omega
    subst j
    intro Y _ _ z v hs U _ _ h8 _ _ _ _ _ _ _ _
    let _ : Group.IsSolvable v.envelope.image := hs
    change ((v.lastCalls v.envelope v.start U).map fun _ => v.d).length ≤ 2^H * 1
    rw [List.length_map,mul_one]
    exact (v.lastCount v.envelope v.start U).trans (Nat.pow_le_pow_right
      (by decide) ((h8 rfl).trans hW))
  | succ k ih =>
    exact dominate_frame K ht (rounds K.main ht (K.engine ℓ) k (j+1) (by omega))
      (leaves (W := W) (ℓ := ℓ) K ht k (j+1) (by omega))
      (history (W := W) (ℓ := ℓ) K ht k (j+1) (by omega))
      (ih (j+1) (by omega))

end Passive

end Mixed
end GI.LogSquared.Positions
end

