module

public import Isomorphism.First.Alternative.Promotion.Price

@[expose] public section

/-!
# Computing the enlarged kernel before compression

The first table contains all isolated generators besides their
original sources. Flattening the first projections gives the exact
list used by the structural solver, in block-major order.
-/

namespace GI.RAM.FrameTable.Promotion

variable {n m : ℕ} (o : Fin n → Fin m) (ps : List (Window.Table n))
    (l : Fin m → Column n)

theorem table_price (hm : m ≤ n) (hp : ps.length ≤ n^2)
    (hg : ∀ a, Represents o a ps [] (l a)) (s : State) (hs : Free s) (h : s.reg 20 = key o) :
    RunsTo assemble (s.set 0 (list ps)) (s.set 1 (vector l)) (800*allowance n) ∧
    (vector l).length ≤ 5*allowance n := by
  have hb := loaded_bank o ps [] s hs.ready
  have hu := (Nat.pow_le_pow_left (input_length o ps hm hp) 4).trans_eq width_four
  exact ⟨(assemble_run o ps l hg s hs h).mono (Nat.mul_le_mul_left _ hu),
    (vector_length l hb hg).trans (Nat.mul_le_mul_left _ hu)⟩

open GI.Faithful

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)

def expand := Program.seq assemble (.seq (move 1 0) (.seq flatten (move 1 0)))

theorem expand_run (s : State) (hs : Free s) (h : s.reg 20 = key t.cell) :
    RunsTo expand (s.set 0 (list (kernel t))) (s.set 0 (list (blocks t)))
      (1000*allowance x.degree) := by
  obtain ⟨hp,hv⟩ := table_price t.cell (kernel t) (column t) t.length (kernel_count t)
    (represents t) s hs h
  have hm := move_empty s (show 1 ≠ 0 by decide) (by decide) (by decide)
    (vector (column t)) (hs 1 (by decide)) (hs 0 (by decide)) (hs 19 (by decide))
  have hf := flatten_run t.m (column t) (s.set 0 (vector (column t)))
    rfl (hs.open'.atZero _)
  rw [State.set_set,State.set_eq _ (hs 0 (by decide)),project,columns] at hf
  have hg := move_empty s (show 1 ≠ 0 by decide) (by decide) (by decide)
    (list (blocks t)) (hs 1 (by decide)) (hs 0 (by decide)) (hs 19 (by decide))
  apply (hp.seq (hm.seq (hf.seq hg))).mono
  have hb := list_time (blocks_count t)
  have hl := raw_size (blocks t) ((blocks_count t).trans (Nat.le_add_right _ _))
  have hn := t.length
  have hw := width_ge (n := x.degree)
  have hu := width_le (n := x.degree)
  rw [Nat.mul_assoc 100]
  omega

theorem install_run_terminal (s : State) (hs : Free s) (h : s.reg 20 = key t.cell) :
    RunsTo assemble (s.set 0 (list (roots (j := t.promote.toInternal) t.frame))) (s.set 1 (installedVector t.frame))
      (800*allowance x.degree) :=
  (table_price t.cell (roots (j := t.promote.toInternal) t.frame) (lookupList (j := t.promote.toInternal) t.frame) t.length (root_count t)
    (FrameTable.represents (j := t.promote.toInternal) t.frame (terminal_pointwise t)) s hs h).1

end GI.RAM.FrameTable.Promotion
