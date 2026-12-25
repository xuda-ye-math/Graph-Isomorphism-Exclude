module

public import Isomorphism.First.Caller.Active.Run

@[expose] public section

/-!
# Active loops with a uniform polynomial space certificate

A leading one schedules another trial. The body removes the bit, runs the
trial and emits the next control bit. Neither the list of states nor the
iteration count is an input to the compiled code.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Run

open GI.RAM GI.RAM.First.Sweep GI.RAM.Formula

def repeatCode (code : Block) :=
  Block.seq (.loop (.top 0) (.seq (.basic (.op (.pop 0))) code)) (.basic (.op (.pop 0)))

theorem drop_flag (s : State) (b : Bool) (u : Bits) :
    RunsTo (.op (.pop 0)) (s.set 0 (b :: u)) (s.set 0 u) 1 := by
  have h := Executes.op (s.set 0 (b :: u)) (.pop 0)
  simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at h
  exact h.within

theorem loop_steps {Q : Type} {P : Q → State → State → Prop} {s : State} {code : Block}
    {m b : ℕ} {u : ℕ → Bits} {l : ℕ → List Q}
    (each : ∀ j, j < m → LocalRun P code (s.set 0 (u j))
      (s.set 0 (decide (j+1 < m) :: u (j+1))) (l j) b)
    (a h : ℕ) (e : a+h = m) :
    LocalRun P (.loop (.top 0) (.seq (.basic (.op (.pop 0))) code))
      (s.set 0 (decide (a < m) :: u a)) (s.set 0 (false :: u m))
      ((List.range' a h).flatMap l) ((b+3)*h+1) := by
  induction h generalizing a with
  | zero =>
    rw [Nat.add_zero] at e
    subst a
    simp only [lt_self_iff_false, decide_false, List.range'_zero, List.flatMap_nil,
      Nat.mul_zero,Nat.zero_add]
    exact LocalRun.stop (by simp [Test.eval])
  | succ h ih =>
    have ha : a < m := by omega
    have act := LocalRun.after (drop_flag s (decide (a < m)) (u a)) (each a ha)
    have next := ih (a+1) (by omega)
    rw [List.range'_succ,List.flatMap_cons]
    exact (LocalRun.step (by simp [Test.eval,ha]) act next).mono
      (by rw [Nat.mul_succ]; omega)

universe v

variable {ι : Type v} {B : ι → Base} (m : ι → ℕ) (u : ι → ℕ → Bits)
    (l : ∀ i, ℕ → List (B i).Request)

theorem iterate
    (each : Run (fun a : Σ i, Fin (m i) => B a.1)
      (fun a => u a.1 a.2.val)
      (fun a => decide (a.2.val+1 < m a.1) :: u a.1 (a.2.val+1))
      (fun a => l a.1 a.2.val))
    {P : ℕ → ℕ} (hp : Poly P)
    (bounds : ∀ i n, (B i).N ≤ n → (u i 0).length ≤ n →
      m i ≤ P n ∧ ∀ j, j ≤ m i → (u i j).length ≤ P n) :
    Run B (fun i => decide (0 < m i) :: u i 0)
      (fun i => u i (m i)) (fun i => (List.range (m i)).flatMap (l i)) := by
  obtain ⟨w,steps⟩ := each
  refine ⟨w,fun deg k hw => ?_⟩
  obtain ⟨b,f,hf,run⟩ := steps deg k hw
  refine ⟨repeatCode b,_,(((hf.comp (Poly.input.add hp)).add (Poly.const 3)).mul hp).add
    (Poly.const 3),?_⟩
  intro i n hn hx s hs
  rw [List.length_cons] at hx
  obtain ⟨hm,hu⟩ := bounds i n hn (by omega)
  have step (j : ℕ) (hj : j < m i) :=
    run ⟨i,j,hj⟩ (n+P n) (hn.trans (Nat.le_add_right _ _))
      ((hu j hj.le).trans (Nat.le_add_left _ _)) s hs
  have h := loop_steps (Q := (B i).Request) (P := port k (B i).W (B i).f)
    (s := s) (code := b) (b := f (n+P n)) (u := u i) (m := m i) (l := l i) step 0 (m i) (by omega)
  rw [← List.range_eq_range'] at h
  exact (h.before (drop_flag s false _)).mono (by
    have := Nat.mul_le_mul_left (f (n + P n) + 3) hm
    omega)

end GI.Graph.FirstPlans.Frame.Layers.Active.Run
