module

public import GIMachine.First.Cap.Fields
public import GIMachine.First.Cap.Power

@[expose] public section

/-!
# Exact search cap with its output-sensitive polynomial bound

All three pieces overwrite the same register and leave the suffix
untouched. The only non-polynomial intermediate value in terms of the
initial header is the scale P. The reserve for a long block covers it.
-/

noncomputable section

namespace GI.RAM.First.Cap

def program (a k : ℕ) :=
  Program.seq (beforePower.code k) (.seq power ((afterPower a).code k))

def coefficient (a : ℕ) := 34 + beforePower.A + (afterPower a).A

def exponent (a : ℕ) := max 2 (max beforePower.b (afterPower a).b)

theorem scale {u v A b e : ℕ} (hu : u ≤ v) (hv : 0 < v) (hb : b ≤ e) :
    A * u^b ≤ A * v^e :=
  Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hu b).trans (Nat.pow_le_pow_right hv hb))

theorem run (a k : ℕ) (x : Data) (s : State) (hh : high k s)
    (h : s.reg 0 = x.query) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = [])
    {N : ℕ} (hN : x.query.length + (Scales.mk x.degree).P + 1 ≤ N) :
    RunsTo (program a k) s (s.set 0 (x.result a)) (coefficient a * N^exponent a) := by
  have hv : 0 < N := by omega
  have hi := (beforePower.run k x s hh h).mono
    (scale (show x.query.length+1 ≤ N by omega) hv
      (show beforePower.b ≤ exponent a by unfold exponent; omega))
  have hp := (power_run ((Scales.mk x.degree).r^2) x.suffix _ (State.set_here s 0 x.index)
    h₂ h₃ h₄).mono (scale (show (Scales.mk x.degree).P+1 ≤ N by omega) hv
      (show 2 ≤ exponent a from le_max_left _ _))
  rw [State.set_set] at hp
  have hx : x.expanded.length+1 ≤ N := by
    simp only [Data.expanded,Data.query,List.length_append,Codec.nat_length] at hN ⊢
    omega
  have ready : high k (s.set 0 x.expanded) := fun i hi => by
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hh i hi
  have ho := ((afterPower a).run k x _ ready (State.set_here ..)).mono
    (scale hx hv (show (afterPower a).b ≤ exponent a by unfold exponent; omega))
  rw [State.set_set] at ho
  refine (hi.seq (hp.seq ho)).mono ?_
  have hn : 0 < N^exponent a := Nat.pow_pos hv
  simp only [coefficient,Nat.add_mul]
  omega

end GI.RAM.First.Cap
