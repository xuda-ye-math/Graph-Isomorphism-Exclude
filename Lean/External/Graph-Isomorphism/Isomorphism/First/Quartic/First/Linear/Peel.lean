module

public import Isomorphism.First.Quartic.First.Linear.Trace
public import GIMachine.Driver.Growth

@[expose] public section

/-!
# Recovering the initial word from the reply history

The parser removes complete records from the front of its input and
stops on the first false marker. Its cost includes every skipped bit.
-/

namespace GI.Quartic.Large.Linear

open GI.RAM GI.RAM.Driver GI.Faithful GI.Faithful.Ordinary Replay

inductive History (x : Bits) : Bits → Prop where
  | initial : History x (false :: x)
  | reply {u} (r : Bits) : History x u → History x (record r u)

theorem history {d : ℕ} {j : Internal d} {F : Frame j} {c : Rules}
    {f : Answers F c} {q : Task F c} {x u v b : Bits} (h : Visit f v b u q)
    (hu : History x u) : History x v := by
  induction q generalizing u with
  | charge _ _ ih => exact ih h hu
  | done =>
    rw [Visit] at h
    exact h.1.symm ▸ hu
  | ask z next ih =>
    rw [Visit] at h
    rcases h with ⟨rfl,_⟩ | h
    · exact hu
    exact ih (f z) h (.reply _ hu)

theorem History.length {x v : Bits} (h : History x v) : x.length < v.length := by
  induction h with
  | initial => exact Nat.lt_succ_self _
  | reply _ _ ih => rw [record_length]; omega

theorem pop (s : State) (i : ℕ) (b : Bool) (v : Bits) :
    RunsTo (.op (.pop i)) (s.set i (b :: v)) (s.set i v) 1 := by
  have h := Executes.op (s.set i (b :: v)) (.pop i)
  rw [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at h
  exact h.within

theorem push (s : State) (i : ℕ) (b : Bool) (v : Bits) :
    RunsTo (.op (.push i b)) (s.set i v) (s.set i (b :: v)) 1 := by
  have h := Executes.op (s.set i v) (.push i b)
  rw [Op.apply,Op.cost,State.set_here,State.set_set] at h
  exact h.within

theorem erase (s : State) (i : ℕ) (hi : s.reg i = []) (v : Bits) :
    RunsTo (clear i) (s.set i v) s (2*v.length+1) := by
  have h := clear_exec (s.set i v) i v (State.set_here ..)
  rw [State.set_set,State.set_eq _ hi] at h
  exact h.within

variable (s : State) (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])

def peel := Program.seq (.loop (.top 0) (release 0)) (.op (.pop 0))

include h₁ h₂

theorem drop_reply (r u : Bits) :
    RunsTo (release 0) (s.set 0 (record r u)) (s.set 0 u) (18*r.length+11) := by
  have a := pop s 0 true (frame r ++ u)
  have b := restore_exec (s.set 0 (frame r ++ u)) (show 1 ≠ 0 by decide)
    (show 1 ≠ 2 by decide) (by decide) r u (by simp [h₁]) (by simp [h₂]) (State.set_here ..)
  rw [State.swap_set _ (show 1 ≠ 0 by decide),State.set_set] at b
  exact ((a.seq b.within).seq (erase (s.set 0 u) 1 (by simp [h₁]) r)).mono (by omega)

theorem peel_run {x v : Bits} (hv : History x v) :
    RunsTo peel (s.set 0 v) (s.set 0 x) (9*v.length+3) := by
  suffices RunsTo (.loop (.top 0) (release 0)) (s.set 0 v) (s.set 0 (false :: x))
      (9*v.length+1) from (this.seq (pop s 0 false x)).mono (by omega)
  induction hv with
  | initial =>
    apply (Executes.loop_stop (by simp [Test.eval])).within.mono
    omega
  | reply r _ ih =>
    apply (RunsTo.loop_step (by simp [Test.eval,Replay.record]) (drop_reply s h₁ h₂ r _) ih).mono
    rw [record_length]
    omega

end GI.Quartic.Large.Linear
