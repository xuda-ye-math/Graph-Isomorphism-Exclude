module

public import GIMachine.Window.Recover

@[expose] public section

/-!
# Register and I/O boundaries of a direct intersection

A direct call replaces the word at register zero. Registers in the
interval from 26 to 26+k, excluding the upper endpoint, are reserved
for a caller. The standalone wrapper moves the answer to register one
and charges explicitly for the move and both external words.
-/

noncomputable section

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window

def scratch (k : ℕ) (s : State) := ∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26+k ≤ i → s.reg i = []

theorem scratch.vacant {k : ℕ} {s : State} (h : scratch k s) : staged k (s.set 0 []) := by
  constructor
  · intro i hi
    by_cases h₀ : i = 0
    · rw [h₀,State.set_here]
    rw [State.set_other _ h₀]
    exact h i (by omega)
  exact h 25 (.inl (by decide))

theorem scratch.initial (k : ℕ) (u : Bits) : scratch k (State.initial u) := by
  intro i hi
  simp only [State.initial,ite_eq_right (show i ≠ 0 by omega)]

def directFactor (k : ℕ) := resolveFactor k + 2

variable {d : ℕ} (x : Input d) (e : ℕ)

theorem combine_price (k : ℕ) :
    1 + (task x).size^10 + resolveFactor k * (spent x e)^120 ≤
      directFactor k * (spent x e)^120 := by
  have h₁ := (minimum x e).trans (Nat.le_self_pow (by decide : 120 ≠ 0) _)
  have h₂ := (Nat.pow_le_pow_right
    ((by decide : 0 < 16).trans_le (task x).small) (by decide : 10 ≤ 12)).trans (reserve x e)
  rw [directFactor,Nat.add_mul]
  have h₃ := Nat.le_self_pow (by decide : 120 ≠ 0) (spent x e)
  omega

def moveResult := Program.seq (transfer 0 2) (transfer 2 1)

theorem move_result (u v : Bits) :
    RunsTo moveResult ((State.initial u).set 0 v) (((State.initial u).set 0 []).set 1 v)
      (10*v.length+3) := by
  have h := transfer_exec ((State.initial u).set 0 v) (show 0 ≠ 2 by decide)
    v (State.set_here ..)
  rw [show ((State.initial u).set 0 v).reg 2 = [] from rfl,List.append_nil] at h
  have he := h.seq (transfer_exec _ (show 2 ≠ 1 by decide) v.reverse (State.set_here ..))
  simp (disch := decide) only [State.set_set,State.set_other,List.length_reverse,
    List.reverse_reverse] at he
  rw [State.set_eq _ (show ((State.initial u).set 0 []).reg 2 = [] from rfl),
    show (State.initial u).reg 1 = [] from rfl,List.append_nil] at he
  exact he.within.mono (by omega)

theorem include_external {u v : Bits} {p : Program} {A m : ℕ}
    (hr : RunsTo p (State.initial u) ((State.initial u).set 0 v) (A * m^120))
    (hi : u.length + v.length ≤ m) (hm : 0 < m) :
    RunsIn (.seq p moveResult) u v ((A + 15)*m^120) := by
  refine (hr.seq (move_result u v)).application (State.set_here ..) ?_
  have h := Nat.le_self_pow (by decide : 120 ≠ 0) m
  rw [Nat.add_mul]
  omega

end GI.RAM.Window
