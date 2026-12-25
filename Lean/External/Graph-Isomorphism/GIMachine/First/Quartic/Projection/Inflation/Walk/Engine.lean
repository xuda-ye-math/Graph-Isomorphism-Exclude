module

public import GIMachine.Graph.Rooted.Formula.Assign
public import GIMachine.Quartic.Aligned.Common.Fields
public import GIMachine.Copy

@[expose] public section

/-!
# Register layout of the reverse traversal

The first spare register saves the capped input. The next holds
the remaining comparison rows. Register zero alternates between
the local requests and the restored paired answer.
-/

namespace GI.RAM.QuarticProjection.Inflation.Walk

open Formula

abbrev saved (k : ℕ) := 33+k
abbrev queue (k : ℕ) := 33+(k+1)
abbrev scratch (k : ℕ) := 33+(k+2)

def ready (k : ℕ) (s : State) := ∀ i, scratch k ≤ i → s.reg i = []

def held (k : ℕ) (s : State) (x : Bits) := s.set (saved k) x

def active (k : ℕ) (s : State) (x todo z : Bits) := ((held k s x).set (queue k) todo).set 0 z

variable {k : ℕ} {s : State}

theorem available (hs : ready k s) (x todo z : Bits) : ready k (active k s x todo z) := by
  intro i hi
  simp only [active,held,queue,saved]
  unfold scratch at hi
  simp (disch := omega) only [State.set_other,hs i hi]

theorem hold (k : ℕ) (s : State) (x todo z : Bits) :
    (active k s x todo z).reg (saved k) = x := by
  simp (disch := omega) only [active,held,saved,queue,State.set_other,State.set_here]

theorem rows (k : ℕ) (s : State) (x todo z : Bits) :
    (active k s x todo z).reg (queue k) = todo := by
  simp (disch := omega) only [active,held,saved,queue,State.set_other,State.set_here]

theorem empty (h : s.reg (queue k) = []) (x z : Bits) :
    active k s x [] z = (held k s x).set 0 z := by
  have he : (held k s x).reg (queue k) = [] :=
    (s.set_other (by unfold queue saved; omega : queue k ≠ saved k) _).trans h
  rw [active,State.set_eq _ he]

theorem row_set (k : ℕ) (s : State) (x todo z w : Bits) :
    (active k s x todo z).set (queue k) w = active k s x w z := by
  rw [active,State.swap_set _ (show 0 ≠ queue k by unfold queue; omega),State.set_set]
  rfl

theorem reply_set (k : ℕ) (s : State) (x todo z w : Bits) :
    (active k s x todo z).set 0 w = active k s x todo w := by
  rw [active,State.set_set]
  rfl

theorem row_nonempty (k : ℕ) (s : State) (x r todo z : Bits) :
    (Test.nonempty (queue k)).eval (active k s x (Driver.frame r ++ todo) z) = true := by
  have h : Driver.frame r ++ todo ≠ [] := by
    intro h
    have e := congrArg List.length h
    rw [List.length_append,Driver.frame_length,List.length_nil] at e
    omega
  simp only [Test.eval,rows,List.isEmpty_eq_false_iff.mpr h,Bool.not_false]

theorem pow_poly (b : ℕ) : Poly (fun n => n^b) :=
  ⟨1,b,fun n => by rw [one_mul]; exact Nat.pow_le_pow_left (Nat.le_succ _) _⟩

theorem priced {g : ℕ → ℕ} (p : Poly g) :
    ∃ C b : ℕ, ∀ n : ℕ, 1 ≤ n → g n ≤ C*n^b := by
  obtain ⟨A,b,h⟩ := p
  refine ⟨A*2^b,b,fun n hn => (h n).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end GI.RAM.QuarticProjection.Inflation.Walk
