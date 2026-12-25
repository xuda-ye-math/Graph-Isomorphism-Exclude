module

public import GIMachine.First.Compiler.Feed
public import GIMachine.First.Schreier.Solver

@[expose] public section

/-!
# A fixed bit program for the actual Schreier solver

The quartic trace estimate pays for the computation. Another quartic
allowance covers both serialized values. Keeping the coefficients
outside the input power yields exponent 480 after compilation.
-/

noncomputable section

namespace GI.RAM.First.Compiler

open GI.Faithful GraphIso.Cost

def actual (k : ℕ) := feed cellSolver k

def actualFee (k : ℕ) := overhead cellSolver k * 17^120 + 2

theorem actualFee_positive (k : ℕ) : 0 < actualFee k := by
  unfold actualFee
  omega

private theorem combine {c u v t : ℕ} (hm : u ≤ c*t) (hd : v ≤ t) (hp : 0 < t) :
    1+u+v ≤ (c+2)*t := by
  rw [Nat.add_mul]
  omega

theorem actual_price (c p x m t u : ℕ)
    (ht : t ≤ 16 * volume p x m ^ 4) (hu : u ≤ volume p x m ^ 4) :
    1 + c * (t+u)^120 + decodeCost p (x*(2*m)) ≤ (c * 17^120 + 2) * volume p x m ^ 480 := by
  generalize he : (480 : ℕ) = e
  have hv := volume_pos p x m
  have h : t + u ≤ 17 * volume p x m ^ 4 := by omega
  have hm := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h 120)
  rw [Nat.mul_pow,← pow_mul,← Nat.mul_assoc,show 4*120=e by omega] at hm
  have hd := (decode_bound p x m).trans (Nat.pow_le_pow_right hv (by omega : 6 ≤ e))
  have hp := hv.trans_le (Nat.le_self_pow (by omega : e ≠ 0) (volume p x m))
  exact combine hm hd hp

variable {p x : ℕ} (k : ℕ) (ps : List (Window.Table p × Window.Table x)) (i j : Fin x)

theorem prepared_run {s : State} (hs : (ports k).ready s) (hd : space s) :
    RunsTo (actual k)
      (s.set 9 (Window.numeral i.val ++ (Window.numeral j.val ++ Request.args ps)))
      (s.set 1 ((Payload.cosetCodec p).option.put (transport ps i j) ++ s.reg 1))
      (actualFee k * volume p x ps.length ^ 480) := by
  obtain ⟨tr,hr,hc,_⟩ := Schreier.entry_run ps i j
  rw [Trace.cost_empty] at hc
  have he := Stacks.Compiler.internal_run base Schreier.entry Schreier.entry_wf
    (x := input ps i j) (v := answer (transport ps i j)) (tr := tr) hr (ports k) hs
  rw [input_wire] at he
  have hu := he.seq (decode_run _ _ (transport_length ps i j) s hd)
  rw [Nat.add_assoc tr.localCost,Nat.add_assoc tr.localCost] at hu
  exact hu.mono (actual_price _ _ _ _ _ _ hc (io ps i j))

theorem actual_run (s : State)
    (hs : s.reg 9 = Window.numeral i.val ++ (Window.numeral j.val ++ Request.args ps))
    (hd : ∀ t, 3 ≤ t → t ≤ 12 → t ≠ 8 → t ≠ 9 → s.reg t = [])
    (hf : ∀ t, 30+k ≤ t → s.reg t = []) :
    RunsTo (actual k) s
      ((s.set 9 []).set 1 ((Payload.cosetCodec p).option.put (transport ps i j) ++ s.reg 1))
      (actualFee k * volume p x ps.length ^ 480) := by
  have hp : (ports k).ready (s.set 9 []) := by
    refine ⟨State.set_here ..,hd 10 (by decide) (by decide) (by decide) (by decide),?_⟩
    intro t ht
    change 30+k ≤ t at ht
    rw [State.set_other _ (by omega : t ≠ 9)]
    exact hf _ ht
  have he : space (s.set 9 []) := by
    intro t ht hu h8 h9
    rw [State.set_other _ h9]
    exact hd t ht hu h8 h9
  have hr := prepared_run k ps i j hp he
  rw [State.set_set,State.set_eq _ hs,State.set_other _ (show 1 ≠ 9 by decide)] at hr
  exact hr

end GI.RAM.First.Compiler
