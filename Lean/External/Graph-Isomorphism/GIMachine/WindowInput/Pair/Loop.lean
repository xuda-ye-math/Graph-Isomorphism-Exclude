module

public import GIMachine.Encoding.Unary
public import GIMachine.Bounded
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# A descending counter that writes a sequence of bit strings

The invariant can describe arbitrary context registers. Each iteration
prepends exactly one word and preserves the counter. The loop itself
decrements the counter and pays for its control operations.
-/

namespace GI.RAM.WindowInput.Pair

variable {n : ℕ} (f : Fin n → Bits)

def firstWords (m : ℕ) (hm : m ≤ n) :=
  (List.ofFn fun i : Fin m => f (i.castLE hm)).flatten

theorem firstWords_next (m : ℕ) (hm : m+1 ≤ n) :
    firstWords f (m+1) hm = firstWords f m (by omega) ++ f ⟨m,hm⟩ := by
  unfold firstWords
  rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append,List.flatten_singleton]
  rfl

def sweep (k : ℕ) (p : Program) := Program.loop (.nonempty k) (.seq p (.op (.pop k)))

variable (k : ℕ) (p : Program) (fee : ℕ) (ok : State → Prop)

theorem sweep_run (hk : 1 ≠ k)
    (keep : ∀ s, ok s → ∀ w v, ok ((s.set 1 w).set k v))
    (body : ∀ s, ok s → ∀ i : Fin n, s.reg k = ones (i.val+1) →
      RunsTo p s (s.set 1 (f i ++ s.reg 1)) fee)
    (m : ℕ) (hm : m ≤ n) (s : State) (hs : ok s) (hc : s.reg k = ones m) :
    RunsTo (sweep k p) s ((s.set k []).set 1 (firstWords f m hm ++ s.reg 1))
      ((fee+3)*m+1) := by
  induction m generalizing s with
  | zero =>
    rw [ones_zero] at hc
    rw [s.set_eq hc,show firstWords f 0 hm = [] from rfl,List.nil_append,State.set_id,
      Nat.mul_zero]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | succ m ih =>
    have ht := (body s hs ⟨m,hm⟩ hc).seq (Executes.op _ (.pop k)).within
    rw [ones_succ] at hc
    simp only [Op.apply,Op.cost,State.set_other _ hk.symm,hc,List.tail_cons] at ht
    have he := RunsTo.loop_step (b := .nonempty k) (by simp [Test.eval,hc]) ht
      (ih (by omega) _ (keep _ hs _ _) (State.set_here ..))
    simp only [State.set_here,State.swap_set _ hk,State.set_set] at he
    rw [firstWords_next,List.append_assoc,Nat.mul_succ]
    exact he.mono (by omega)

end GI.RAM.WindowInput.Pair
