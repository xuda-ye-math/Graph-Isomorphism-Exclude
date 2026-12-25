module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLeafFrame

@[expose] public section

/-!
# A common scan cap for the terminal and final enumerations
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

def Scans : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, _ => True
  | k+1, b, d, H => scanRate 1*(b+d^2) ≤ H ∧
      Scans k (widthRate*b) (radiusRate*d) H

def scanAllowance : ℕ → ℕ
  | 0 => 0
  | k+1 => scanRate 1 + scanAllowance k * (widthRate + radiusRate^2)

private theorem scan_step {s c w r b d H : ℕ}
    (h : (s + c*(w+r^2))*(b+d^2) ≤ H) :
    s*(b+d^2) ≤ H ∧ c*(w*b+(r*d)^2) ≤ H := by
  rw [add_mul] at h
  refine ⟨(Nat.le_add_right _ _).trans h,?_⟩
  refine le_trans ?_ ((Nat.le_add_left _ _).trans h)
  rw [mul_assoc, mul_pow,add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))

theorem scans_of_rate (h : scanAllowance k*(b+d^2) ≤ H) : Scans k b d H := by
  induction k generalizing b d with
  | zero => exact True.intro
  | succ k ih =>
    rw [scanAllowance] at h
    exact ⟨(scan_step h).1,ih (scan_step h).2⟩

def leafHistory : History p ℓ t W j := by
  intro Y _ _ z v hs _ s r _ a
  let _ : Group.IsSolvable v.envelope.image := hs
  let inputs : Inputs p Y z v.envelope := K.inputs ht go v.envelope
  let x := frameRun K.main inputs v v.start (fun hp => ⟨s hp,⟨r⟩⟩)
  exact x.log.events.flatMap (Event.terminalDims (issuedAt ht go m K a 0))

def History.Dominated (k H : ℕ) (m n : History p ℓ t W j) :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits} (v : Instance p Y z)
    (hs : Group.IsSolvable (perm v.q.incl).toPerm.range) (U : Bases v)
    (s : 0 < v.d → PanelState p ℓ v.P) (r : InRound t (pairRate 1) W j v.P)
    (h8 : j = 8 → v.active ≤ (pairRate 1 * Named.orderRate)^8 * W)
    {a b d : ℕ}, (∀ hp, (s hp).radius = a) → v.P.widthSum ≤ b → z.r ≤ d →
    z.M ≤ H → Scans k b d H →
    (m v hs U s r h8 a).length ≤ 2^H * (n v hs U s r h8 a).length

end Passive

end Mixed
end GI.LogSquared.Positions
end

