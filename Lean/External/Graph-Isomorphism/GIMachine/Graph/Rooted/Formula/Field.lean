module

public import GIMachine.Graph.Rooted.Formula.Skip
public import GIMachine.Graph.Rooted.Formula.Tabulate

@[expose] public section

/-!
# Compiling total field lookup

The table and index can themselves be computed expressions. No index
validity or shape hypothesis is carried by the generated program.
-/

namespace GI.RAM.Formula

variable {α : Type} {Γ : Context α} {w : α → Bits} {n : α → ℕ}

theorem Word.marker (h : Word Γ w) : Word Γ (fun x => Formula.marker (w x)) := by
  suffices r : Word Γ (fun x => (Formula.marker (w x)).reverse) from
    r.reverse.congr (fun _ => List.reverse_reverse _)
  apply h.stage
  intro L
  refine ⟨.seq (skipOnes L.base) (transfer L.base L.dst), _,
    ((Poly.const 7).mul Poly.input).add (Poly.const 3), ?_⟩
  intro s x t a le
  have step := skipOnes_run _ (State.set_here s L.base (w x))
  rw [State.set_set] at step
  have run := step.seq (transfer_exec _ L.output.ne' _ (State.set_here ..)).within
  rw [State.set_set, s.set_eq (a.free _ le_rfl), State.set_other _ L.output.ne] at run
  have := marker_length (w x)
  exact run.mono (by omega)

theorem Word.afterFields (h : Word Γ w) (hn : Num Γ n) :
    Word Γ (fun x => Formula.afterFields (w x) (n x)) := by
  suffices r : Word Γ (fun x => (Formula.afterFields (w x) (n x)).reverse) from
    r.reverse.congr (fun _ => List.reverse_reverse _)
  apply h.stage₂ hn.ones
  intro L
  refine ⟨.seq (skipFields L.base (L.base+1)) (transfer L.base L.dst), _,
    ((Poly.input.mul (((Poly.const 2).mul Poly.input).add (Poly.const 6))).add
      ((Poly.const 5).mul Poly.input)).add (Poly.const 3), ?_⟩
  intro s x t a le lt
  rw [ones_length] at lt
  have e : L.base ≠ L.base+1 := by omega
  have step := skipFields_run (s := (s.set L.base (w x)).set (L.base+1) (ones (n x))) e
    (w x) (n x) (by simp) (State.set_here ..)
  rw [State.swap_set _ e.symm, State.set_set, State.set_set,
    State.set_eq _ ((a.next _).free _ (Nat.le_refl (L.base+1)))] at step
  have run := step.seq (transfer_exec _ L.output.ne' _ (State.set_here ..)).within
  rw [State.set_set, s.set_eq (a.free _ le_rfl), State.set_other _ L.output.ne] at run
  have := afterFields_length (w x) (n x)
  have cost := Nat.mul_le_mul lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 6)
  exact run.mono (by omega)

theorem Word.headField (h : Word Γ w) : Num Γ (fun x => field (w x) 0) := by
  have tail := h.marker
  apply (tail.iteEmpty (Num.const _ 0).ones (h.length.sub tail.length).ones).congr
  intro x
  simp only [field_head, apply_ite ones]

theorem Num.field (hn : Num Γ n) (h : Word Γ w) :
    Num Γ (fun x => Formula.field (w x) (n x)) :=
  (h.afterFields hn).headField.congr (fun _ => field_afterFields ..)

theorem Word.field (h : Word Γ w) (hn : Num Γ n) :
    Num Γ (fun x => Formula.field (w x) (n x)) := hn.field h

end GI.RAM.Formula
