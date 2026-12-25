module

public import GIReduce.Bound.Height.Initial.Scale
public import Isomorphism.First.Quartic.Ordinary.Residual.PaidCost

@[expose] public section

/-!
# Physical replay with visible ordinary children

The initial measurement is computed from the original packet.
The insertion pass runs before the first dispatch. The same
chronological tape then controls the suspension stack.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Prepare

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary

set_option exponentiation.threshold 1024

variable {m d n : ℕ} {j : Internal d} {l : List (Bits × Bits)} {v out y : Bits}
    (P : Prepare m) (K : Kernels)

private theorem saved {s : State} (hs : Ports (6+m) s) (w : Bits) :
    Ports (7+m) (s.set (32+m) w) := by
  constructor
  · intro i hi
    rw [State.set_other _ (by omega : i ≠ 32+m)]
    exact hs.1 i hi
  intro i hi
  rw [State.set_other _ (by omega : i ≠ 32+m)]
  exact hs.2 i (by omega)

theorem replay (hd : 5 ≤ d) (F : Frame j) (he : F.Exact) (entry : Large.Entry F)
    (hc : j.Compact) (fee : ℕ)
    (trace : Trace m d K.code (initialVisible F) y l n)
    (paid : n ≤ j.measure^(GI.Bound.HeightScale.visitExponent) *
      (K.factor * (2+d+j.measure+(packet F).length+fee)^K.power))
    (seen : Seen v out (false :: (source F).input) l y)
    (s : State) (hs : Ports (6+m) s) (hd' : s.reg 26 = Codec.nat.put d) :
    let N := 2+d+fee+v.length
    RunsTo (P.paidCode K) (s.set 0 v) (s.set 0 out) (P.coefficient K * N ^ P.exponent K) := by
  obtain ⟨pre,rest,hl,hv,ho⟩ := seen
  rw [hl] at trace
  rw [hv,ho]
  let w := history (false :: (source F).input) pre
  let N := 2+d+fee+w.length
  have h₀ : (packet F).length + (tape pre).length ≤ w.length := tape_length _ _
  have h₁ : (packet F).length ≤ N := by unfold N; omega
  have h₂ : (tape pre).length ≤ N := by unfold N; omega
  have h₃ := input_size F h₁
  have h₄ : j.measure ≤ 16 + N := (source F).visible.trans (Nat.add_le_add_left h₁ 16)
  have h₅ : 2+d+j.measure+(packet F).length+fee ≤ 16+2*N := by
    have hx : j.measure ≤ 16 + (packet F).length := (source F).visible
    unfold N
    omega
  have hn := paid.trans (Nat.mul_le_mul (Nat.pow_le_pow_left h₄ _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₅ _)))
  have head := reverseTape_linear m s hs (source F).input pre
  have init := (source F).run m s hs pre
  have put := P.run d hd j F he entry hc _ (saved hs (tape pre))
  have run := trace.run s hs hd'
  refine (head.seq (init.seq (put.seq run))).mono (le_trans ?_ (P.total K
    (show 1 ≤ N by unfold N; omega)))
  unfold cost
  exact Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show w.length ≤ N from Nat.le_add_left _ _)) _)
    (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right h₁ _) _)) _)
      (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right h₁ _) _)) _)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h₃ _) h₂) hn) _))))

end GI.Quartic.OrdinaryRAM.Prepare
