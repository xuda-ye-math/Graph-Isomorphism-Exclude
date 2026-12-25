module

public import GIMachine.Graph.Rooted.Formula.Stage
public import GIMachine.Driver.Move
public import GIMachine.Encoding.Maximum

@[expose] public section

/-!
# Arithmetic and conditional expressions

Counters are actual strings of one bits. Subtraction pops paired bits until
the subtrahend is exhausted. Empty words stay empty under further pops.
Conditionals restore the temporary register before entering either arm.
-/

namespace GI.RAM.Formula

variable {α : Type} {Γ : Context α} {w f g : α → Bits} {m n u v : α → ℕ}

theorem Word.reverse (h : Word Γ w) : Word Γ (fun x => (w x).reverse) := by
  apply h.stage
  intro L
  refine ⟨transfer L.base L.dst, _, ((Poly.const 5).mul Poly.input).add (Poly.const 1), ?_⟩
  intro s x t a le
  have run := transfer_exec (s.set L.base (w x)) L.output.ne' _ (State.set_here ..)
  rw [State.set_set, s.set_eq (a.free _ le_rfl), State.set_other _ L.output.ne] at run
  exact run.within.mono (by omega)

theorem Word.length (h : Word Γ w) : Num Γ (fun x => (w x).length) := by
  apply h.stage
  intro L
  refine ⟨.seq (Driver.record L.base (L.base+1) L.dst) (clear (L.base+1)), _,
    ((Poly.const 9).mul Poly.input).add (Poly.const 3), ?_⟩
  intro s x t a le
  have below := L.output
  have run := Driver.record_exec (s.set L.base (w x))
    (show L.base ≠ L.base+1 by omega) L.output.ne' (show L.base+1 ≠ L.dst by omega)
    _ (State.set_here ..)
  rw [State.set_set, s.set_eq (a.free _ le_rfl),
    State.set_other _ (show L.base+1 ≠ L.base by omega), a.free _ (by omega),
    List.append_nil, State.set_other _ L.output.ne,
    State.swap_set _ (show L.base+1 ≠ L.dst by omega)] at run
  have done := run.seq (clear_exec _ _ _ (State.set_here ..))
  rw [State.set_set, State.set_eq _ ((a.dst _).free _ (by omega)), List.length_reverse] at done
  exact done.within.mono (by omega)

theorem Word.dropReverse (h : Word Γ w) (hn : Num Γ n) :
    Word Γ (fun x => ((w x).drop (n x)).reverse) := by
  apply h.stage₂ hn.ones
  intro L
  refine ⟨.seq (cancel (L.base+1) L.base) (transfer L.base L.dst), _,
    ((Poly.const 9).mul Poly.input).add (Poly.const 3), ?_⟩
  intro s x t a le lt
  rw [ones_length] at lt
  have e : L.base+1 ≠ L.base := by omega
  have run := cancel_exec ((s.set L.base (w x)).set (L.base+1) (ones (n x))) e
    (n x) (State.set_here ..)
  rw [State.set_set, State.set_eq _ ((a.next _).free _ (Nat.le_refl (L.base+1))),
    State.set_other _ e.symm, State.set_here, State.set_set] at run
  have done := run.seq (transfer_exec _ L.output.ne' _ (State.set_here ..))
  rw [State.set_set, s.set_eq (a.free _ le_rfl), State.set_other _ L.output.ne,
    List.length_drop] at done
  exact done.within.mono (by omega)

theorem Word.drop (h : Word Γ w) (hn : Num Γ n) :
    Word Γ (fun x => (w x).drop (n x)) :=
  (h.dropReverse hn).reverse.congr (fun _ => List.reverse_reverse _)

theorem Num.sub (hm : Num Γ m) (hn : Num Γ n) : Num Γ (fun x => m x - n x) :=
  (hm.ones.drop hn).congr (fun _ => ones_drop ..)

theorem Num.index (Γ : Context α) : Num Γ.bind (fun x => x.2) := by
  have h : Num Γ.bind (fun x => x.2+1) := Word.input Γ.bind none
  exact (h.sub (Num.const _ 1)).congr (fun _ => Nat.add_sub_cancel _ _)

/-- Branch on a single machine test on a computed word. -/
theorem Word.branch {answer : α → Bool} (h : Word Γ w) (test : ℕ → Test)
    (spec : ∀ (x : α) (s : State) (i : ℕ), (test i).eval (s.set i (w x)) = answer x)
    (hf : Word Γ f) (hg : Word Γ g) :
    Word Γ (fun x => if answer x then f x else g x) := by
  apply h.stage
  intro L
  obtain ⟨p, b, hb, left⟩ := hf L
  obtain ⟨q, c, hc, right⟩ := hg L
  refine ⟨.branch (test L.base) (.seq (clear L.base) p) (.seq (clear L.base) q), _,
    ((((Poly.const 2).mul Poly.input).add (Poly.const 3)).add hb).add hc, ?_⟩
  intro s x t a le
  have done := clear_exec (s.set L.base (w x)) L.base _ (State.set_here ..)
  rw [State.set_set, s.set_eq (a.free _ le_rfl)] at done
  cases hx : answer x with
  | true =>
    have yes := (spec x s L.base).trans hx
    exact (RunsTo.choose_yes yes (done.within.seq (left s x t a))).mono (by omega)
  | false =>
    have no := (spec x s L.base).trans hx
    exact (RunsTo.choose_no no (done.within.seq (right s x t a))).mono (by omega)

theorem Word.iteEmpty (h : Word Γ w) (hf : Word Γ f) (hg : Word Γ g) :
    Word Γ (fun x => if w x = [] then f x else g x) :=
  (h.branch (answer := fun x => (w x).isEmpty) Test.empty
    (fun _ _ _ => by simp [Test.eval]) hf hg).congr (fun _ => by simp)

theorem Word.iteTop (h : Word Γ w) (hf : Word Γ f) (hg : Word Γ g) :
    Word Γ (fun x => if (w x).headD false then f x else g x) :=
  h.branch Test.top (fun _ _ _ => by simp [Test.eval]) hf hg

theorem Word.iteLe (hm : Num Γ m) (hn : Num Γ n) (hf : Word Γ f) (hg : Word Γ g) :
    Word Γ (fun x => if m x ≤ n x then f x else g x) := by
  apply ((hm.sub hn).ones.iteEmpty hf hg).congr
  intro x
  simp [← List.length_eq_zero_iff, Nat.sub_eq_zero_iff_le]

theorem Word.iteLt (hm : Num Γ m) (hn : Num Γ n) (hf : Word Γ f) (hg : Word Γ g) :
    Word Γ (fun x => if m x < n x then f x else g x) :=
  Word.iteLe (hm.add (Num.const _ 1)) hn hf hg

theorem Word.iteEq (hm : Num Γ m) (hn : Num Γ n) (hf : Word Γ f) (hg : Word Γ g) :
    Word Γ (fun x => if m x = n x then f x else g x) := by
  apply (Word.iteLe hm hn (Word.iteLe hn hm hf hg) hg).congr
  intro x
  split_ifs <;> first | rfl | omega

theorem Num.iteLe (hm : Num Γ m) (hn : Num Γ n) (hu : Num Γ u) (hv : Num Γ v) :
    Num Γ (fun x => if m x ≤ n x then u x else v x) :=
  (Word.iteLe hm hn hu.ones hv.ones).congr (fun _ => by simp only [apply_ite RAM.ones])

theorem Num.iteLt (hm : Num Γ m) (hn : Num Γ n) (hu : Num Γ u) (hv : Num Γ v) :
    Num Γ (fun x => if m x < n x then u x else v x) :=
  (Word.iteLt hm hn hu.ones hv.ones).congr (fun _ => by simp only [apply_ite RAM.ones])

theorem Num.iteEq (hm : Num Γ m) (hn : Num Γ n) (hu : Num Γ u) (hv : Num Γ v) :
    Num Γ (fun x => if m x = n x then u x else v x) :=
  (Word.iteEq hm hn hu.ones hv.ones).congr (fun _ => by simp only [apply_ite RAM.ones])

end GI.RAM.Formula
