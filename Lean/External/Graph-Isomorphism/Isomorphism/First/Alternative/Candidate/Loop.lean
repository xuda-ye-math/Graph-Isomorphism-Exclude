module

public import Isomorphism.First.Alternative.Candidate.Layout
public import Isomorphism.First.Alternative.Candidate.Test

@[expose] public section

/-!
# Resolving proposed children with a finite loop

The loop exits immediately for a final answer. For an admissible
recursive question it hands the request to the stack driver. For a
rejected proposal it runs the fixed direct program, returns the reply
to the local continuation, and processes its next proposal.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Alternative.Candidate

open GI.RAM GI.RAM.Driver GI.Graph.FirstPlans.Alternative.Direct GI.Faithful.Window

def step (k : ℕ) (B : Code) : Program :=
  .seq (.op (.pop (buffer k).temp))
    (WindowGuard.test k (.op (.push registers.mode true))
      (.seq (RAM.Window.directProgram (5+k)) B.resume))

def loop (k : ℕ) (B : Code) := Program.loop (.nonempty (buffer k).temp) (step k B)

def resolved (k : ℕ) (B : Code) : Code :=
  ⟨.seq B.enter (loop k B), .seq B.resume (loop k B)⟩

def fee (k N : ℕ) := (244 + RAM.Window.directFactor (5+k)) * N^120

theorem fee_bound {N v : ℕ} (k : ℕ) (hp : 0 < N) (hv : v ≤ N) :
    236*N^4 + 8 + RAM.Window.directFactor (5+k) * v^120 ≤ fee k N := by
  have h₁ : 1 ≤ N^120 := Nat.one_le_pow _ _ hp
  have h₂ := Nat.pow_le_pow_right hp (by decide : 4 ≤ 120)
  have h₃ := Nat.mul_le_mul_left (RAM.Window.directFactor (5+k)) (Nat.pow_le_pow_left hv 120)
  rw [fee, Nat.add_mul]
  omega

variable {k d : ℕ} (B : Code) (e : ℕ) (y : Faithful.Input d)
    (s : State) (hs : (inner k).prepared d s) (tail : Bits) (n : ℕ) (rest : Bits)

include hs

theorem direct :
    let r := Faithful.Window.apply Bridge.algorithm e y
    RunsTo (RAM.Window.directProgram (5+k))
      (staged k s tail y.payload.encode (saved n rest))
      (staged k s tail (y.encodeReply r.1) (saved n rest))
      (RAM.Window.directFactor (5+k) * r.2^120) := by
  have he := RAM.Window.direct_run (5+k) e y (staged k s tail y.payload.encode (saved n rest))
    (by simp [staged, Registers.state, registers, buffer, show 0 ≠ 29+k by omega])
    (staged_scratch s hs tail y.payload.encode (saved n rest))
  simp only [staged, Registers.state, State.swap_set _ (show 29+k ≠ 0 by omega),
    State.swap_set _ (show 28 ≠ 0 by decide), State.set_set, registers, buffer] at he
  exact he

theorem tested {yes no : Program} {N m : ℕ} {t : State}
    (hn : n+1 ≤ N) (hy : y.degree+1 ≤ N)
    (exec : RunsTo (if y.degree^4 ≤ n^3 then yes else no)
      (staged k s tail y.payload.encode (saved n rest)) t m) :
    RunsTo (.seq (.op (.pop (buffer k).temp)) (WindowGuard.test k yes no))
      (pending k s tail y.payload.encode (saved n rest)) t (1+1+(236*N^4 + m)) := by
  apply (pop_pending s hs tail _ _).seq
  apply WindowGuard.test_run k n y.degree N ((Faithful.Payload.bodyCodec y.degree).put
    y.payload.data) rest hn hy (State.set_here ..) _ _ exec
  · simp [Registers.state, registers, Faithful.Payload.encode, show 0 ≠ 29+k by omega]
    rfl
  · exact fun i hi hu => staged_scratch s hs tail _ _ i (.inl ⟨hi,hu⟩)

theorem admitted {N : ℕ} (hn : n+1 ≤ N) (hy : y.degree+1 ≤ N) (ht : y.degree^4 ≤ n^3) :
    RunsTo (loop k B) (pending k s tail y.payload.encode (saved n rest))
      ((buffer k).child s tail y.payload.encode (saved n rest)) (fee k N) := by
  have hr : RunsTo (step k B) (pending k s tail y.payload.encode (saved n rest))
      ((buffer k).child s tail y.payload.encode (saved n rest)) (1+1+(236*N^4 + 1)) := by
    apply tested y s hs tail n rest hn hy
    rw [ite_eq_left ht]
    exact accept s hs tail _ _
  have he := RunsTo.loop_step (b := .nonempty (buffer k).temp)
    (by simp [Test.eval, pending]) hr
    ((Executes.loop_stop (child_stop s hs tail _ _)).within)
  exact he.mono (by have := fee_bound k (by omega : 0 < N) (le_refl N); omega)

theorem rejected {N i j : ℕ} {u t : State} (hn : n+1 ≤ N) (hy : y.degree+1 ≤ N)
    (ht : ¬ y.degree^4 ≤ n^3) (hv : (Faithful.Window.apply Bridge.algorithm e y).2 ≤ N)
    (cont : RunsTo B.resume (staged k s tail
      (y.encodeReply (Faithful.Window.apply Bridge.algorithm e y).1) (saved n rest)) u i)
    (next : RunsTo (loop k B) u t j) :
    RunsTo (loop k B) (pending k s tail y.payload.encode (saved n rest)) t (fee k N + i + j) := by
  have hr : RunsTo (step k B) (pending k s tail y.payload.encode (saved n rest)) u
      (1+1+(236*N^4 + (1+RAM.Window.directFactor (5+k) *
        (Faithful.Window.apply Bridge.algorithm e y).2^120 + i))) := by
    apply tested y s hs tail n rest hn hy
    rw [ite_eq_right ht]
    exact (direct e y s hs tail n rest).seq cont
  have he := RunsTo.loop_step (b := .nonempty (buffer k).temp)
    (by simp [Test.eval, pending]) hr next
  exact he.mono (by have := fee_bound k (by omega : 0 < N) hv; omega)

end GI.Graph.FirstPlans.Alternative.Candidate
