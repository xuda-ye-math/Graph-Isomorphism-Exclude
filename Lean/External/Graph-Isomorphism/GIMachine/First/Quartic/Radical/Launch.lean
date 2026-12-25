module

public import GIMachine.First.Quartic.Radical.Front
public import GIMachine.First.Cap.Program

@[expose] public section

/-!
# Launching the uniform preparation program

One finite program computes the scale and prepares the full radical,
including a possibly empty chain. Every register except zero is restored.
The polynomial uses the lengths of the two packets, the degree and the
request scale. No first-factor oracle is required.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Launch

open GI.Tables GI.RAM.First.Quartic.Request

variable (deg : ℕ) (r : Rates)

def program := Program.seq (front deg).code
  (.seq Cap.power ((Request.build r).code (deg+13)))

def factor := 34 + (front deg).A + (Request.build r).A

def exponent := max 2 (max (front deg).b (Request.build r).b)

def coefficient := factor deg r * 10 ^ exponent deg r

def width (y : Request) :=
  GI.Quartic.requestScale y.d + y.original.length + y.d + y.table.encode.length + 2

theorem launch (y : Request) (s : State) (hh : high (deg+13) s)
    (hd : s.reg 26 = Codec.nat.put y.d) (ht : s.reg (30+deg) = y.original)
    (hw : s.reg 0 = y.table.encode) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) :
    RunsTo (program deg r) s (s.set 0 (y.output r))
      (factor deg r * (y.input.length+1)^exponent deg r) := by
  have hv : 0 < y.input.length+1 := Nat.succ_pos _
  have initial := ((front deg).run y s hh hd ht hw).mono
    (Cap.scale (le_refl _) hv (show (front deg).b ≤ exponent deg r by unfold exponent; omega))
  have he : 2 ^ (y.d ^ 2) + 1 ≤ y.input.length + 1 := by
    rw [input_length,GI.Quartic.requestScale]
    omega
  have power := (Cap.power_run (y.d ^ 2) y.body _ (State.set_here s 0 y.start)
    h₂ h₃ h₄).mono (Cap.scale he hv (show 2 ≤ exponent deg r from le_max_left _ _))
  rw [State.set_set] at power
  have ready : high (deg+13) (s.set 0 y.input) := fun i hi => by
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hh i hi
  have finish := ((Request.build r).run (deg+13) y _ ready (State.set_here ..)).mono
    (Cap.scale (le_refl _) hv (show (Request.build r).b ≤ exponent deg r by unfold exponent; omega))
  rw [State.set_set] at finish
  refine (initial.seq (power.seq finish)).mono ?_
  have hp : 0 < (y.input.length+1)^exponent deg r := Nat.pow_pos hv
  simp only [factor,Nat.add_mul]
  omega

theorem run (y : Request) (s : State) (hh : high (deg+13) s)
    (hd : s.reg 26 = Codec.nat.put y.d) (ht : s.reg (30+deg) = y.original)
    (hw : s.reg 0 = y.table.encode) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) :
    RunsTo (program deg r) s (s.set 0 (y.output r))
      (coefficient deg r * (width y)^exponent deg r) := by
  refine (launch deg r y s hh hd ht hw h₂ h₃ h₄).mono ?_
  rw [coefficient,Nat.mul_assoc,← Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [input_length,width]
  omega

end GI.RAM.First.Quartic.Launch
