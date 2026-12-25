module

public import GIMachine.Window.Reserve

@[expose] public section

/-!
# A bit routine returning the exact compressed direct reply

The program first relocates the recorded degree, then projects the
squares and finally compresses the resulting list. The caller gets
exactly the bits of the original direct algorithm's result, including
its choice of representative and its deterministic generator order.
-/

noncomputable section

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window

variable {k : ℕ} {s : State}

def staged (k : ℕ) (s : State) := vacant (k+1) s ∧ s.reg 25 = []

theorem staged.low (h : staged k s) (i : ℕ) (hi : i ≤ 25) : s.reg i = [] := by
  by_cases he : i = 25
  · exact he ▸ h.2
  exact h.1 i (.inl (by omega))

theorem staged.workspace (h : staged k s) (u : Bits) (n : ℕ) :
    Projection.workspace (Compact.source s u n) :=
  ⟨h.1.decode_ready.1,h.low 1 (by decide),h.low 8 (by decide),h.low 9 (by decide),
    h.low 10 (by decide)⟩

theorem degree_run (h : staged k s) (w : Bits) (n : ℕ) :
    Executes (transfer 25 7) ((s.set 0 w).set 25 (ones n))
      (Compact.source s w n) (5*n+1) := by
  have he := transfer_exec ((s.set 0 w).set 25 (ones n)) (show 25 ≠ 7 by decide)
    (ones n) (State.set_here ..)
  simp (disch := decide) only [State.set_set,State.set_other,h.low 7 (by decide),
    ones_length,ones_reverse,List.append_nil] at he
  rw [State.set_eq _ (show (s.set 0 w).reg 25 = [] from h.2)] at he
  exact he

def recover (k : ℕ) := Program.seq (.seq (transfer 25 7) Projection.program)
  ((Compact.program (k+1)).rename swapIO)

variable {d : ℕ} (x : Input d) (e : ℕ)

theorem recover_run {r : (task x).Reply} (hr : (task x).Valid r) (h : staged k s) :
    RunsTo (recover k) ((s.set 0 ((task x).respond r)).set 25 (ones x.degree))
      (s.set 0 (x.encodeReply (restore x r)))
      ((Compact.coefficient (k+1)+4) * (spent x e)^120) := by
  obtain ⟨a,ha,hm,hp⟩ := project_exact x hr
  have hd := degree_run h ((task x).respond r) x.degree
  have hj := hp (Compact.source s ((task x).respond r) x.degree) rfl (State.set_here ..) (h.workspace ((task x).respond r) x.degree)
  rw [Compact.source,set_order _ (show 0 < 7 by decide),State.set_set,
    State.set_eq _ (h.low 0 (by decide)),set_order _ (show 1 < 7 by decide)] at hj
  have hc := swapped_degree h.1 (Compact.run_reply a _ hm h.1)
  rw [ha] at hc
  have hu := hd.within.seq hj
  refine (hu.seq hc).mono ?_
  have ha₁ := transfer_bound x e
  have ha₂ := projection_bound x e
  have ha₃ := Nat.mul_le_mul_left (Compact.coefficient (k+1))
    (Nat.pow_le_pow_left (compact_bound x e) 120)
  have ha₄ := (minimum x e).trans (Nat.le_self_pow (by decide : 120 ≠ 0) _)
  rw [Nat.add_mul]
  omega

def resolve (k : ℕ) := Program.seq ((service (k+1)).rename swapIO) (recover k)

def resolveFactor (k : ℕ) := coefficient (k+1) + (Compact.coefficient (k+1)+4) + 1

theorem resolve_run (h : staged k s) :
    RunsTo (resolve k) ((s.set 1 (task x).encode).set 25 (ones x.degree))
      (s.set 0 (x.encodeReply (GI.Faithful.Window.apply Bridge.algorithm e x).1))
      (resolveFactor k * (spent x e)^120) := by
  have hu := (service_back (task x) k x.degree h.1).mono
    (Nat.mul_le_mul_left _ (solve_bound x e))
  have hr := hu.seq (recover_run x e (Bridge.correct (task x)) h)
  refine hr.mono ?_
  have hh := (minimum x e).trans (Nat.le_self_pow (by decide : 120 ≠ 0) _)
  simp only [resolveFactor,Nat.add_mul,Nat.one_mul]
  omega

end GI.RAM.Window
