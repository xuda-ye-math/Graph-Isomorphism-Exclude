module

public import Isomorphism.LogSquared.Feedback.Standalone

@[expose] public section

/-!
# Composition and bounded loops on a single work tape

The loop condition is read from the first bit of the current state. A
semantic step index places a bound on the run. It is never passed to the
body as a second input. A charged block restores all other registers.
-/

namespace GIE.Machine

open GI GI.RAM GI.RAM.First GI.RAM.First.Labels GI.LogSquared.Feedback

universe u

variable {ι : Type u} {N d : ι → ℕ} {x y z : ι → Bits} {k : ℕ}

theorem transform (h : Transform x y) (hp : Paid N d (fun i => (x i).length)) :
    Implements k N d x y := by
  obtain ⟨p,A,b,run⟩ := h.program
  obtain ⟨a,c,fee⟩ := (Paid.const N d A).mul ((hp.add (Paid.const N d 1)).pow b)
  exact ⟨p k, a, c, fun i s hs _ => (run k i s hs).mono (fee i)⟩

theorem compose (h : Implements k N d x y) (g : Implements k N d y z) :
    Implements k N d x z := by
  obtain ⟨p,a,b,r⟩ := h
  obtain ⟨q,c,e,t⟩ := g
  have H : Paid N d (fun i => LogSquaredBudget a b (N i) (d i)) := ⟨a,b,fun _ => le_rfl⟩
  have G : Paid N d (fun i => LogSquaredBudget c e (N i) (d i)) := ⟨c,e,fun _ => le_rfl⟩
  obtain ⟨a',b',fee⟩ := ((Paid.const N d 1).add H).add G
  exact ⟨p.seq q, a', b', fun i s hs h₀ =>
    ((r i s hs h₀).seq (t i s hs h₀)).mono (fee i)⟩

theorem output_paid (h : Implements k N d x y) (hp : Paid N d (fun i => (x i).length)) :
    Paid N d (fun i => (y i).length) := by
  obtain ⟨p,a,b,r⟩ := h
  have H : Paid N d (fun i => LogSquaredBudget a b (N i) (d i)) := ⟨a,b,fun _ => le_rfl⟩
  exact (hp.add H).mono fun i => (r i).length

theorem loop_cost {p : Program} (w : ℕ → Bits) (m fee : ℕ)
    (run : ∀ j < m, Charge p k (w j) (w (j+1)) fee)
    (more : ∀ j < m, (w j).headD false = true)
    (done : (w m).headD false = false) :
    Charge (.loop (.top 0) p) k (w 0) (w m) (m * (1+fee) + 1) := by
  intro s hs hc
  suffices ∀ j ≤ m, RunsTo (.loop (.top 0) p) (s.set 0 (w j)) (s.set 0 (w m))
      ((m-j) * (1+fee) + 1) by simpa using this 0 (Nat.zero_le _)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    exact (Executes.loop_stop (by simp only [Test.eval,State.set_here,done])).within
  | of_succ j hj ih =>
    have test : (Test.top 0).eval (s.set 0 (w j)) = true := by simp only [Test.eval,State.set_here,more j hj]
    apply (RunsTo.loop_step test (run j hj s hs hc) ih).mono
    rw [show m-j = (m-(j+1))+1 by omega, Nat.succ_mul]
    omega

variable {m : ι → ℕ} {w : ι → ℕ → Bits}

theorem iterate (count : Paid N d m)
    (body : Implements k (fun i : Σ i, Fin (m i) => N i.1) (fun i => d i.1)
      (fun i => w i.1 i.2.val) (fun i => w i.1 (i.2.val+1)))
    (more : ∀ i j, j < m i → (w i j).headD false = true)
    (done : ∀ i, (w i (m i)).headD false = false) :
    Implements k N d (fun i => w i 0) (fun i => w i (m i)) := by
  obtain ⟨p,a,b,r⟩ := body
  have H : Paid N d (fun i => LogSquaredBudget a b (N i) (d i)) := ⟨a,b,fun _ => le_rfl⟩
  obtain ⟨a',b',fee⟩ := (count.mul ((Paid.const N d 1).add H)).add (Paid.const N d 1)
  refine ⟨.loop (.top 0) p, a', b', fun i s hs hc => ?_⟩
  exact (loop_cost (w i) (m i) (LogSquaredBudget a b (N i) (d i))
    (fun j hj => r ⟨i,⟨j,hj⟩⟩) (more i) (done i) s hs hc).mono (fee i)

theorem pull_paid {κ : Type*} {v : ι → ℕ} (h : Paid N d v) (e : κ → ι) :
    Paid (fun j => N (e j)) (fun j => d (e j)) (fun j => v (e j)) := by
  obtain ⟨a,b,r⟩ := h
  exact ⟨a,b,fun j => r (e j)⟩

end GIE.Machine
