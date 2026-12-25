module

public import Isomorphism.SingleExponential.Chief.Rows.Large
public import Isomorphism.SingleExponential.Chief.Mixed.Root

@[expose] public section

/-!
# Reading the work and request scales of the adaptive degree

The absolute padding floor contributes a fixed constant. The other
floor is at most the binary logarithm of the dimension plus one.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.SingleExponential GI.RAM.ShortRead
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

theorem adaptive_work_bound {d m : ℕ} (hm : 0 < m) :
    (adaptive d m).W ≤ (workScale d * Scales.vectorPadSeed.W) * (2 * m) := by
  have hu : (adaptive d m).d ≤ d + Scales.vectorPadSeed.d + (1 + Nat.log 2 m) := by
    apply max_le
    · exact (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)
    rw [Nat.add_comm 1]
    exact (Nat.add_le_add_right (Nat.sqrt_le_self _) _).trans (Nat.le_add_left _ _)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans ?_
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,pow_one]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hm.ne'))

variable {α : Type} {Γ : Context α} {d m : α → ℕ}
    (hd : Num Γ d) (hw : Num Γ (fun i => workScale (d i)))
    (hm : Num Γ m) (hp : ∀ i, 0 < m i)

include hd hw hm hp

theorem adaptive_work : Num Γ (fun i => (adaptive (d i) (m i)).W) := by
  have h := (hw.mul (Num.const Γ Scales.vectorPadSeed.W)).mul ((Num.const Γ 2).mul hm)
  exact (Cap.capped h (ChiefScan.Layers.adaptive_num hd hm)).congr fun i =>
    min_eq_right (adaptive_work_bound (hp i))

theorem adaptive_request (h₅ : ∀ i, 5 ≤ d i) : Num Γ (fun i => (adaptive (d i) (m i)).P) := by
  have h := ChiefScan.Layers.adaptive_num hd hm
  have he := Cap.fixed_power (Cap.log_num (h.add (Num.const Γ 2))) 2
  exact (Cap.capped (Cap.fixed_power (adaptive_work hd hw hm hp) 64) he).congr fun i =>
    min_eq_right ((adaptive (d i) (m i)).P_le_W_pow
      ((by decide : 2 ≤ 5).trans ((h₅ i).trans (adaptive_ge _ _))))

theorem adaptive_raised :
    Num Γ (fun i => 2 ^ (GI.Position.Batches.Mixed.Vector.Enumeration.raised
      (adaptive (d i) (m i))).d) := by
  apply ((Cap.fixed_power (adaptive_work hd hw hm hp) 2).mul (Num.const Γ 4)).congr
  intro i
  let s := adaptive (d i) (m i)
  change (2 ^ s.d)^2 * 4 = 2 ^ (2 * s.d + 2)
  rw [← Nat.pow_mul,Nat.mul_comm s.d,Nat.pow_add]

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
