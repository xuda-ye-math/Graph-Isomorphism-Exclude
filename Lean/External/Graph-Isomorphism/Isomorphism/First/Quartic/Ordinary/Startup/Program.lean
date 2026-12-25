module

public import Isomorphism.First.Quartic.Ordinary.Startup.Prefix
public import Isomorphism.First.Quartic.Ordinary.Startup.Charge
public import Isomorphism.First.Alternative.Promotion.Program

@[expose] public section

/-!
# Unary startup for ordinary linear replay

The exponent is prepended to register zero. The power routine replaces
this prefix by a unary field whose delimiter is then consumed. Only
register two differs between the given state and the returned one.
-/

namespace GI.Quartic.Large.Linear.Engine.Startup

open GI.RAM GI.RAM.FrameTable.Promotion

structure Block (k : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (s : State), Ports (6+k) s → s.reg 26 = Codec.nat.put d →
    ∀ v y : Bits, RunsTo code ((s.set 0 v).set 1 y)
      (((s.set 0 v).set 1 y).set 2 (ones (Scales.mk d).F)) (A*(2+d+(Scales.mk d).F)^b)

private def expand : Program := .seq First.Cap.power (readUnary 0 2)

private theorem expand_run (d : ℕ) (s : State) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = [])
    (h₄ : s.reg 4 = []) :
    RunsTo expand (s.set 0 (Codec.nat.put (d*loglogUp d) ++ s.reg 0))
      (s.set 2 (ones (Scales.mk d).F)) (1+32*((Scales.mk d).F+1)^2+(4*(Scales.mk d).F+3)) := by
  have hp := First.Cap.power_run (d*loglogUp d) (s.reg 0)
    (s.set 0 (Codec.nat.put (d*loglogUp d) ++ s.reg 0)) (State.set_here ..)
    h₂ h₃ h₄
  rw [State.set_set] at hp
  have hr := readUnary_exec (s.set 0 (Codec.nat.put (Scales.mk d).F ++ s.reg 0))
    (by decide : 0 ≠ 2) (Scales.mk d).F (s.reg 0) (State.set_here ..)
  rw [State.set_set, State.set_id, State.set_other _ (by decide : 2 ≠ 0), h₂,
    List.append_nil] at hr
  exact hp.seq hr.within

private theorem cost (A b d m : ℕ) :
    1+A*(d+2)^b+(1+32*(m+1)^2+(4*m+3)) ≤ (A+41)*(2+d+m)^(max b 2) := by
  let v := 2+d+m
  have hv : 0 < v := by unfold v; omega
  have h₀ := First.Cap.scale (A:=A) (show d+2 ≤ v by unfold v; omega) hv (le_max_left b 2)
  have h₁ := First.Cap.scale (A:=32) (show m+1 ≤ v by unfold v; omega) hv (le_max_right b 2)
  have h₂ : m ≤ v^(max b 2) := (show m ≤ v by unfold v; omega).trans
    (Nat.le_self_pow (by omega) _)
  have h₃ : 0 < v^(max b 2) := Nat.pow_pos hv
  change _ ≤ (A+41)*v^(max b 2)
  rw [Nat.add_mul]
  omega

theorem exists_block (k : ℕ) : Nonempty (Block k) := by
  obtain ⟨p,A,b,prep⟩ := prepare k
  refine ⟨⟨.seq p expand,A+41,max b 2,?_⟩⟩
  intro d hd s hs hreg v y
  let z := (s.set 0 v).set 1 y
  have high : ∀ i, 32+k ≤ i → z.reg i = [] := by
    intro i hi
    unfold z
    rw [State.set_other _ (by omega : i ≠ 1), State.set_other _ (by omega : i ≠ 0)]
    exact hs.2 i (by omega)
  have head : z.reg 26 = Codec.nat.put d := hreg
  have pr := prep d z head high
  have ex := expand_run d z (hs.1 2 (by decide)) (hs.1 3 (by decide)) (hs.1 4 (by decide))
  exact (pr.seq ex).mono (cost A b d _)

noncomputable def block (k : ℕ) : Block k := Classical.choice (exists_block k)

end GI.Quartic.Large.Linear.Engine.Startup
