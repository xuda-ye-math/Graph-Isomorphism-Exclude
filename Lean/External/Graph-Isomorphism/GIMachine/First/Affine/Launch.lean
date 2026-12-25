module

public import GIMachine.First.Affine.Front
public import GIMachine.First.Cap.Program

@[expose] public section

/-!
# Radical preparation on the affine caller's registers

The unary scale is computed once, between the small header calculation
and the iteration over normal sections. The proof charges it to the same
budget as the input to the latter computation.
-/

noncomputable section

namespace GI.RAM.First.Affine.Launch

open GI.Tables

variable {a : ℕ} (deg : ℕ) (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (R : RadicalComputer r aut) (L : RefinementComputer)

def program := Program.seq (Front.build deg).code
  (.seq Cap.power ((Request.build r aut R L).code (deg+13)))

def coefficient := 34 + (Front.build deg).A + (Request.build r aut R L).A

def exponent := max 2 (max (Front.build deg).b (Request.build r aut R L).b)

theorem run (p : Front) (y : Request) (h : p.output = y.start)
    (s : State) (hh : high (deg+13) s) (hd : s.reg 26 = Codec.nat.put p.d)
    (ht : s.reg (30+deg) = p.original) (hw : s.reg 0 = p.input)
    (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = [])
    (n : ℕ) (hn : p.d+1 ≤ n) (ho : p.original.length ≤ n) (hi : p.input.length ≤ n)
    (hy : y.input.length ≤ n) :
    RunsTo (program deg r aut R L) s (s.set 0 (y.output r aut))
      (coefficient deg r aut R L * (n+1)^exponent deg r aut R L) := by
  have hv : 0 < n+1 := Nat.succ_pos _
  have start := ((Front.build deg).run p s n hh hd ht hw hn ho hi).mono
    (Cap.scale (le_refl _) hv
      (show (Front.build deg).b ≤ exponent deg r aut R L by unfold exponent; omega))
  rw [h] at start
  have he : (Scales.mk y.d).P+1 ≤ n+1 := by
    rw [Request.input,List.length_append,Codec.nat_length] at hy
    omega
  have power := (Cap.power_run ((Scales.mk y.d).r^2) y.body _ (State.set_here s 0 y.start)
    h₂ h₃ h₄).mono (Cap.scale he hv (show 2 ≤ exponent deg r aut R L from le_max_left _ _))
  rw [State.set_set] at power
  have ready : high (deg+13) (s.set 0 y.input) := fun i hi => by
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hh i hi
  have finish := ((Request.build r aut R L).run (deg+13) y _ ready (State.set_here ..)).mono
    (Cap.scale (show y.input.length+1 ≤ n+1 by omega) hv
      (show (Request.build r aut R L).b ≤ exponent deg r aut R L by unfold exponent; omega))
  rw [State.set_set] at finish
  refine (start.seq (power.seq finish)).mono ?_
  have hp : 0 < (n+1)^exponent deg r aut R L := Nat.pow_pos hv
  simp only [coefficient,Nat.add_mul]
  omega

end GI.RAM.First.Affine.Launch
