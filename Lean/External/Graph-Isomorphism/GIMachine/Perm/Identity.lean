module

public import GIMachine.Encoding.Perm
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Emitting the identity permutation

The program counts down in register 2 and prepends each one-based label.
Register 3 is temporary and register 4 retains a copy of the order.
-/

namespace GI.RAM

def emitStep : Program :=
  .seq (.op (.push 1 false)) (.seq (copy 2 1 3) (.op (.pop 2)))

def emitEntries : Program := .loop (.nonempty 2) emitStep

def entryCost : Nat → Nat
  | 0 => 1
  | n + 1 => 13 * (n + 1) + 8 + entryCost n

theorem emitStep_exec (s : State) (n : Nat) (hc : s.reg 2 = ones (n + 1)) (ht : s.reg 3 = []) :
    Executes emitStep s
      ((s.set 2 (ones n)).set 1 (Codec.nat.put (n + 1) ++ s.reg 1))
      (13 * (n + 1) + 7) := by
  let t := s.set 1 (false :: s.reg 1)
  have hcopy := copy_exec t (i := 2) (j := 1) (k := 3)
    (by decide) (by decide) (by decide) (by simp [t, ht])
  have h := (Executes.op s (.push 1 false)).seq (hcopy.seq (Executes.op _ (.pop 2)))
  simp [Op.apply, Op.cost, t, hc, ones_succ, State.swap_set _ (show 1 ≠ 2 by decide)] at h
  rw [wire_unary, ones_succ, List.cons_append, show 13 * (n + 1) + 7 =
      1 + 1 + (1 + (13 * (n + 1) + 3) + 1) by omega]
  exact h

theorem emitEntries_exec (s : State) (n : Nat) (hc : s.reg 2 = ones n) (ht : s.reg 3 = []) :
    Executes emitEntries s
      ((s.set 2 []).set 1 (identityEntries n ++ s.reg 1)) (entryCost n) := by
  induction n generalizing s with
  | zero =>
    simp only [ones_zero] at hc
    rw [s.set_eq hc, identityEntries_zero, List.nil_append, State.set_id, entryCost]
    exact .loop_stop (by simp [Test.eval, hc])
  | succ n ih =>
    have h := Executes.loop_step (b := .nonempty 2) (by simp [Test.eval, hc, ones_succ])
      (emitStep_exec s n hc ht) (ih _ (by simp) (by simp [ht]))
    simp only [State.swap_set _ (show 1 ≠ 2 by decide), State.set_set, State.set_here] at h
    rw [identityEntries_succ, List.append_assoc, entryCost,
      show 13 * (n + 1) + 8 = 1 + (13 * (n + 1) + 7) by omega]
    exact h

theorem entryCost_le (n : Nat) : entryCost n ≤ 13 * n ^ 2 + 8 * n + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [entryCost]
    refine le_trans (Nat.add_le_add_left ih _) ?_
    calc
      _ ≤ 13 * (n + 1) + 8 + (13 * n ^ 2 + 8 * n + 1) + 13 * n := Nat.le_add_right _ _
      _ = _ := by ring

def emitIdentity : Program :=
  .seq (copy 2 4 3) (.seq emitEntries (.seq (prependUnary 4 1) (.op (.push 1 true))))

def identityCost (n : Nat) := 18 * n + 10 + entryCost n

theorem emitIdentity_exec (s : State) (n : Nat) (hc : s.reg 2 = ones n)
    (ht : s.reg 3 = []) (hd : s.reg 4 = []) :
    Executes emitIdentity s ((s.set 2 []).set 1
      ((Codec.answer n).put (some (Equiv.refl _)) ++ s.reg 1)) (identityCost n) := by
  have hcopy := copy_exec s (i := 2) (j := 4) (k := 3) (by decide) (by decide) (by decide) ht
  rw [hc, hd, List.append_nil, ones_length] at hcopy
  have h := hcopy.seq ((emitEntries_exec _ n (by simp [hc]) (by simp [ht])).seq
    ((prependUnary_exec _ (show 4 ≠ 1 by decide) n (by simp)).seq
      (Executes.op _ (.push 1 true))))
  simp [Op.apply, Op.cost, State.swap_set _ (show 2 ≠ 4 by decide),
    State.swap_set _ (show 1 ≠ 4 by decide), s.set_eq hd] at h
  rw [positive_put, entries_refl, List.cons_append, List.append_assoc, identityCost,
    show 18 * n + 10 + entryCost n =
      1 + (13 * n + 3) + (1 + entryCost n + (1 + (5 * n + 3) + 1)) by omega]
  exact h

end GI.RAM
