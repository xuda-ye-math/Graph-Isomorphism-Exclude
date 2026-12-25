module

public import GIMachine.Window.Quartic.Service
public import GIMachine.Window.Recover
public import GIReduce.Bound.Quartic.Window.Charge

@[expose] public section

/-!
# Restoring the direct answer within its observed charge

The saved unary degree stays in register 25 throughout the call.
Projection and compression reuse the original program. Their bounds
depend only on the polynomial reserve at the direct node.
-/

noncomputable section

namespace GI.RAM.QuarticWindow

open GI.Faithful GI.Faithful.Window
open GI.Quartic.Window (algorithm solve)

variable {d k : ℕ} (x : Input d) {s : State}

private theorem budget {B : ℕ} (hp : (task x).size^12 ≤ B) :
    5*x.degree + 1 ≤ B^120 ∧ (task x).size^21 ≤ B^120 ∧
    Window.Compact.estimate x.degree (2*(task x).n*(2*(task x).n)) ≤ B ∧ 16 ≤ B^120 := by
  have hs := (task x).small
  have hm : 16 ≤ B := hs.trans ((Nat.le_self_pow (by decide : 12 ≠ 0) _).trans hp)
  have hₚ : (task x).size^21 ≤ B^120 := by
    have h := Nat.pow_le_pow_left hp 2
    rw [← pow_mul] at h
    exact (Nat.pow_le_pow_right (by omega) (by decide : 21 ≤ 12*2)).trans
      (h.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hd := Nat.mul_le_mul (show 5 ≤ (task x).size by omega) (Window.Projection.degree_bound x)
  have he : 5*x.degree + 1 ≤ (task x).size^2 := by rw [sq]; omega
  exact ⟨he.trans ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 21)).trans hₚ), hₚ,
    (Window.reserve_arithmetic x.degree).trans hp,
    hm.trans (Nat.le_self_pow (by decide : 120 ≠ 0) _)⟩

/-- Recover the exact compressed reply, including its generator order. -/
theorem recover_run {r : (task x).Reply} (hr : (task x).Valid r)
    (h : Window.staged k s) {B : ℕ} (hp : (task x).size^12 ≤ B) :
    RunsTo (Window.recover k) ((s.set 0 ((task x).respond r)).set 25 (ones x.degree))
      (s.set 0 (x.encodeReply (restore x r)))
      ((Window.Compact.coefficient (k+1) + 4) * B^120) := by
  obtain ⟨a, ha, hm, project⟩ := Window.project_exact x hr
  have hd := Window.degree_run h ((task x).respond r) x.degree
  have hj := project (Window.Compact.source s ((task x).respond r) x.degree)
    rfl (State.set_here ..) (h.workspace _ _)
  rw [Window.Compact.source, Window.set_order _ (show 0 < 7 by decide), State.set_set,
    State.set_eq _ (h.low 0 (by decide)), Window.set_order _ (show 1 < 7 by decide)] at hj
  have hc := Window.swapped_degree h.1 (Window.Compact.run_reply a _ hm h.1)
  rw [ha] at hc
  refine ((hd.within.seq hj).seq hc).mono ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := budget x hp
  have := Nat.mul_le_mul_left (Window.Compact.coefficient (k+1)) (Nat.pow_le_pow_left h₃ 120)
  rw [Nat.add_mul]
  omega

def resolve (k : ℕ) := Program.seq ((service (k+1)).rename Window.swapIO) (Window.recover k)

def resolveFactor (k : ℕ) := coefficient (k+1) + (Window.Compact.coefficient (k+1) + 4) + 1

theorem minimum (e : ℕ) : 16 ≤ (solve e x).2 :=
  (task x).small.trans (Actual.size_le algorithm e x)

theorem resolve_run (e : ℕ) (h : Window.staged k s) :
    RunsTo (resolve k) ((s.set 1 (task x).encode).set 25 (ones x.degree))
      (s.set 0 (x.encodeReply (solve e x).1))
      (resolveFactor k * (solve e x).2^120) := by
  have ht := h.1.retain (ones x.degree)
  have hu := Window.swapped ht (service_run (task x) (k+1) ht (GI.Quartic.Window.paid e x).2)
  rw [Window.set_order _ (show 1 < 25 by decide), Window.set_order _ (show 0 < 25 by decide)] at hu
  have hr := recover_run x (GI.Quartic.Window.correct (task x)) h
    (show (task x).size^12 ≤ (solve e x).2 from Actual.power_le algorithm e x)
  refine (hu.seq hr).mono ?_
  have := (minimum x e).trans (Nat.le_self_pow (by decide : 120 ≠ 0) _)
  simp only [resolveFactor, Nat.add_mul, Nat.one_mul]
  omega

end GI.RAM.QuarticWindow
