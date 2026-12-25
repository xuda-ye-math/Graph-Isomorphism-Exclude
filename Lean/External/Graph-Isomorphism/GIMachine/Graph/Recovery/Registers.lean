module

public import GIMachine.Graph.Recovery.Reset

@[expose] public section

/-!
# A uniform sweep width computed from the witness syntax

Only a destination can increase a stack. Each transition adds at most
one bit, even for an indirect load. Neither bound is a runtime argument.
-/

namespace GI.RAM.Recovery

def writes : Op → ℕ
  | .push i _ | .pop i | .load _ i => i+1
  | .store .. => 0

def span : Program → ℕ
  | .skip => 0
  | .op a => writes a
  | .seq p q | .branch _ p q => max (span p) (span q)
  | .loop _ b => span b

def within (k : ℕ) (todo : List Program) : Prop := ∀ p ∈ todo, span p ≤ k

def bounded (k h : ℕ) (s : State) : Prop :=
  (∀ i, k ≤ i → s.reg i = []) ∧ ∀ i, (s.reg i).length ≤ h

variable {k h : ℕ} {s t : State}

theorem bounded.mono (hs : bounded k h s) {m : ℕ} (le : h ≤ m) : bounded k m s :=
  ⟨hs.1,fun i => Nat.le_trans (hs.2 i) le⟩

theorem bounded.write (hs : bounded k h s) {i : ℕ} (hi : i < k)
    {w : Bits} (hw : w.length ≤ h+1) : bounded k (h+1) (s.set i w) := by
  constructor
  · intro j hj
    rw [State.set_other _ (by omega : j ≠ i),hs.1 j hj]
  · intro j
    by_cases he : j = i
    · subst j; rwa [State.set_here]
    · rw [State.set_other _ he]
      exact Nat.le_succ_of_le (hs.2 j)

theorem bounded.op (hs : bounded k h s) (a : Op) (ha : writes a ≤ k) :
    bounded k (h+1) (a.apply s) := by
  cases a with
  | push i b => exact hs.write ha (Nat.succ_le_succ (hs.2 i))
  | pop i => exact hs.write ha (by simp; have := hs.2 i; omega)
  | load j i => exact hs.write ha (Nat.succ_le_succ (hs.2 i))
  | store j i => exact ⟨hs.1,fun x => Nat.le_succ_of_le (hs.2 x)⟩

theorem bounds_step {p : Program} {ps : List Program}
    (hu : within k (p::ps)) (hs : bounded k h s) :
    within k (step p ps s).2.todo ∧ bounded k (h+1) (step p ps s).2.state := by
  have more := hs.mono (Nat.le_succ h)
  cases p <;> simp [within,span,step] at hu ⊢
  · exact ⟨hu,more⟩
  · exact ⟨hu.2,hs.op _ hu.1⟩
  · exact ⟨⟨Nat.le_trans (Nat.le_max_left _ _) hu.1, Nat.le_trans (Nat.le_max_right _ _) hu.1, hu.2⟩,more⟩
  · split <;> exact ⟨⟨Nat.le_trans (by omega) hu.1, hu.2⟩,more⟩
  · split
    · simp only [List.forall_mem_cons,span]; exact ⟨⟨hu.1,hu⟩,more⟩
    · exact ⟨hu.2,more⟩

theorem bounds_halt {z : Config} {n : ℕ} (run : Halts z n t)
    (hu : within k z.todo) (hs : bounded k h z.state) : bounded k (h+n) t := by
  induction run generalizing h with
  | done => exact hs
  | @next p ps s t c n z move _ ih =>
    have step' := bounds_step (p := p) (ps := ps) hu hs
    have pos := step_positive p ps s
    rw [move] at step' pos
    exact (ih step'.1 step'.2).mono (by dsimp at pos; omega)

def width (p : Program) := max 1 (span p)

theorem initial_bounds (p : Program) (w : Bits) : bounded (width p) w.length (State.initial w) := by
  constructor
  · intro i hi
    have : 1 ≤ width p := Nat.le_max_left _ _
    simp [State.initial,show i ≠ 0 by omega]
  · intro i
    simp only [State.initial]
    split <;> simp

theorem reuse {p : Program} {w : Bits} {limit : ℕ}
    (run : RunsTo p (State.initial w) t limit) (mem : t.mem = fun _ => false)
    (gap : ℕ) (saved : State) :
    RunsTo (reusable p (width p) gap)
      (First.Restrict.Shift.embed gap saved (State.initial w))
      (First.Restrict.Shift.embed gap saved (cleanOutput (t.reg 1)))
      (1 + limit + (width p * (2*(w.length+limit)+2) + 1)) := by
  obtain ⟨c,hc,le⟩ := run
  have hb := bounds_halt hc.halts (by simp [within,width,Nat.le_max_right]) (initial_bounds p w)
  exact reusable_run ⟨c,hc,le⟩ hb.1 mem
    (fun i => Nat.le_trans (hb.2 i) (Nat.add_le_add_left le _)) gap saved

end GI.RAM.Recovery
