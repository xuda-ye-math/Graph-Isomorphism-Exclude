module

public import GIMachine.First.Restrict.Shift
public import GIMachine.Stack

@[expose] public section

/-!
# Reusing a bank of witness registers

The sweep skips the answer stack. A finite compiled bank has fixed width,
so the sweep is linear in a bound on stack height. It never changes memory.
-/

namespace GI.RAM.Recovery

/-- Clear all positions strictly below k except the answer at position one. -/
def sweep : ℕ → Program
  | 0 => .skip
  | k+1 => .seq (if k = 1 then .skip else clear k) (sweep k)

def after (s : State) (k : ℕ) : State :=
  ⟨fun i => if i < k ∧ i ≠ 1 then [] else s.reg i, s.mem⟩

theorem sweep_run (k h : ℕ) (s : State) (height : ∀ i, (s.reg i).length ≤ h) :
    RunsTo (sweep k) s (after s k) (k * (2*h+2) + 1) := by
  induction k generalizing s with
  | zero =>
    have he : after s 0 = s := by simp [after]
    rw [he,Nat.zero_mul]
    exact (Executes.skip s).within
  | succ k ih =>
    rw [sweep,Nat.succ_mul]
    by_cases hk : k = 1
    · have he : after s (k+1) = after s k := by
        subst k
        unfold after
        congr 1
        funext i
        split_ifs <;> first | rfl | omega
      rw [ite_eq_left hk,he]
      exact ((Executes.skip s).within.seq (ih s height)).mono (by omega)
    · have he : after s (k+1) = after (s.set k []) k := by
        unfold after State.set
        congr 1
        funext i
        by_cases hi : i = k
        · subst i; simp [hk]
        · simp [hi,show i < k+1 ↔ i < k by omega]
      rw [ite_eq_right hk,he]
      have shorter : ∀ i, ((s.set k []).reg i).length ≤ h := by
        intro i
        by_cases h' : i = k
        · subst i; simp
        · rw [State.set_other _ h']; exact height _
      exact ((clear_exec s k _ rfl).within.seq (ih _ shorter)).mono (by have := height k; omega)

def cleanOutput (w : Bits) := (State.initial []).set 1 w

theorem after_eq {s : State} {k : ℕ} (outside : ∀ i, k ≤ i → s.reg i = [])
    (mem : s.mem = fun _ => false) :
    after s k = cleanOutput (s.reg 1) := by
  unfold after cleanOutput State.set State.initial
  rw [mem]
  congr 1
  funext i
  by_cases h : i = 1
  · subst i; simp
  · by_cases hi : i < k
    · simp [hi,h]
    · simp [hi,h,outside i (by omega)]

/-- Reserve registers 1 through gap for the caller. The input is consumed
and the answer survives in register gap+1. All other local registers return
empty. No time or size bound is passed as a program input. -/
def reusable (p : Program) (width gap : ℕ) : Program :=
  First.Restrict.Shift.code gap (.seq p (sweep width))

theorem reusable_run {p : Program} {width cost height : ℕ} {w : Bits} {s : State}
    (exec : RunsTo p (State.initial w) s cost)
    (outside : ∀ i, width ≤ i → s.reg i = []) (mem : s.mem = fun _ => false)
    (short : ∀ i, (s.reg i).length ≤ height) (gap : ℕ) (saved : State) :
    RunsTo (reusable p width gap)
      (First.Restrict.Shift.embed gap saved (State.initial w))
      (First.Restrict.Shift.embed gap saved (cleanOutput (s.reg 1)))
      (1 + cost + (width * (2*height+2) + 1)) := by
  rw [← after_eq outside mem]
  exact First.Restrict.Shift.run gap saved (exec.seq (sweep_run _ _ _ short))

end GI.RAM.Recovery
