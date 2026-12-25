module

public import GIMachine.Gate
public import GIMachine.Encoding.Unary
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Tabulating words by a descending unary loop

A body sees the one-based index and prepends a word to an arbitrary
output suffix. The final order of the words is increasing.
-/

namespace GI.RAM.GraphControl

variable {n key dst count scratch fee : ℕ} {s : State} {p : Program}

def collectWords (key : ℕ) (p : Program) : Program :=
  .loop (.nonempty key) (.seq p (.op (.pop key)))

def tabulate (count key scratch : ℕ) (p : Program) : Program :=
  .seq (copy count key scratch) (collectWords key p)

def tableFee (n fee : ℕ) := n * (fee+3) + 13*n + 5

def prefixWords (f : Fin n → Bits) (k : ℕ) (h : k ≤ n) : Bits :=
  (List.ofFn fun i : Fin k => f (i.castLE h)).flatten

theorem prefixWords_succ (f : Fin n → Bits) (k : ℕ) (h : k+1 ≤ n) :
    prefixWords f (k+1) h = prefixWords f k (by omega) ++ f ⟨k,h⟩ := by
  unfold prefixWords
  rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  rfl

def Writes (s : State) (key dst : ℕ) (p : Program) (f : Fin n → Bits) (fee : ℕ) : Prop :=
  ∀ (i : Fin n) (tail : Bits),
    RunsTo p ((s.set dst tail).set key (ones (i.val+1)))
      ((s.set dst (f i ++ tail)).set key (ones (i.val+1))) fee

theorem collectWords_run {f : Fin n → Bits}
    (h : Writes s key dst p f fee) (hk : s.reg key = [])
    (hne : key ≠ dst) (k : ℕ) (he : k ≤ n) (tail : Bits) :
    RunsTo (collectWords key p) ((s.set dst tail).set key (ones k))
      (s.set dst (prefixWords f k he ++ tail)) (k * (fee+3) + 1) := by
  induction k generalizing tail with
  | zero =>
    have clear : (s.set dst tail).reg key = [] := (State.set_other _ hne _).trans hk
    simp only [prefixWords, List.ofFn_zero, List.flatten_nil, List.nil_append, ones_zero,
      State.set_eq _ clear, Nat.zero_mul]
    exact (Executes.loop_stop (s := s.set dst tail) (b := .nonempty key)
      (p := .seq p (.op (.pop key))) (by simp [Test.eval, clear])).within
  | succ k ih =>
    let i : Fin n := ⟨k,he⟩
    let t := s.set dst (f i ++ tail)
    have pop : Executes (.op (.pop key)) (t.set key (ones (k+1))) (t.set key (ones k)) 1 := by
      simpa [Op.apply, Op.cost, ones_succ] using Executes.op (t.set key (ones (k+1))) (.pop key)
    have run := RunsTo.loop_step (b := .nonempty key) (by simp [Test.eval, i, ones_succ])
      ((h i tail).seq pop.within) (ih (by omega) _)
    rw [prefixWords_succ, List.append_assoc, Nat.succ_mul]
    exact run.mono (by omega)

theorem tabulate_run {f : Fin n → Bits}
    (h : Writes s key dst p f fee) (hn : s.reg count = ones n) (hk : s.reg key = [])
    (hs : s.reg scratch = []) (h₁ : count ≠ key) (h₂ : count ≠ scratch)
    (h₃ : key ≠ scratch) (h₄ : key ≠ dst) :
    RunsTo (tabulate count key scratch p) s
      (s.set dst ((List.ofFn f).flatten ++ s.reg dst)) (tableFee n fee) := by
  have cp := copy_exec s h₁ h₂ h₃ hs
  rw [hn, hk, List.append_nil, ones_length] at cp
  have run := collectWords_run h hk h₄ n le_rfl (s.reg dst)
  rw [State.set_id] at run
  exact (cp.within.seq run).mono (by unfold tableFee; omega)

theorem tableFee_mono {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    tableFee n a ≤ tableFee n b :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)) _) _

end GI.RAM.GraphControl
