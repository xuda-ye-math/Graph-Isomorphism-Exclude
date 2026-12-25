module

public import GIMachine.WindowInput.Isolate
public import GIMachine.WindowInput.Pair.Discard
public import GIMachine.First.Request.Prepare
public import Isomorphism.First.Alternative.Register.Slot

@[expose] public section

/-!
# Reading a permutation or the first projection of a pair

A shared loop reads a counted list. It retains the exact order of
the selected tables using a reverse stack and a running count.
-/

namespace GI.RAM.FrameTable.Promotion

open Window

variable {n : ℕ} {α : Type} {c : Codec α} {f : α → Table n} {p : Program}

structure Clear (s : State) : Prop where
  h₂ : s.reg 2 = []
  h₄ : s.reg 4 = []
  h₇ : s.reg 7 = []

theorem Clear.move {s : State} (h : Clear s) {i : ℕ} (hi : i = 0 ∨ 8 ≤ i) (w : Bits) :
    Clear (s.set i w) := by
  obtain ⟨a,b,c⟩ := h
  constructor <;> rwa [State.set_other _ (by omega)]

def Reads (c : Codec α) (f : α → Table n) (p : Program) :=
  ∀ (a : α) (w : Bits) (s : State), s.reg 0 = c.put a ++ w → Clear s →
    RunsTo p s ((s.set 0 w).set 12 (((Codec.permutation n).put (f a)).reverse ++ s.reg 12))
      (65*(n+1)^2)

open WindowInput in
def table : Program := .seq (.seq (.seq count pushDegree) sliceEntries) (clear 7)

open WindowInput in
theorem table_run (a : Table n) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation n).put a ++ w) (hc : Clear s) :
    RunsTo table s ((s.set 0 w).set 12 (((Codec.permutation n).put a).reverse ++ s.reg 12))
      (50*(n+1)^2) := by
  rw [permutation_put,List.append_assoc,← labels_eq] at h
  have hr := (count_run n _ s h hc.h₂ hc.h₄ hc.h₇).seq (pushDegree_run n _ hc.h₄ (by simp))
  have hl := hr.seq
    (sliceEntries_run (values a) n (values_lt a) w _ (by simp) (by simp [values_length]))
  have he := hl.seq (clear_exec _ 7 (ones n) (by simp)).within
  simp (disch := decide) only [set_order,State.set_set,State.set_other,State.set_here,
    values_length,labels_eq,← List.append_assoc,← List.reverse_append,← permutation_put,
    ones_length] at he
  rw [State.set_eq _ (show (s.set 0 w).reg 2 = [] from hc.h₂),
    State.set_eq _ (show (s.set 0 w).reg 7 = [] from hc.h₇)] at he
  apply he.mono
  ring_nf
  omega

theorem read_table : Reads (Codec.permutation n) id table :=
  fun a w s h hc => (table_run a w s h hc).mono (Nat.mul_le_mul_right _ (by decide))

def first : Program := .seq table WindowInput.Pair.dropTable

theorem read_first : Reads ((Codec.permutation n).pair (Codec.permutation n)) Prod.fst first := by
  rintro ⟨a,b⟩ w s h hc
  change s.reg 0 = ((Codec.permutation n).put a ++ (Codec.permutation n).put b) ++ w at h
  rw [List.append_assoc] at h
  have hr := table_run a _ s h hc
  have he := hr.seq (WindowInput.Pair.dropTable_run b w _ (by simp) hc.h₂)
  rw [State.swap_set _ (show 12 ≠ 0 by decide),State.set_set] at he
  apply he.mono
  ring_nf
  omega

def rows (p : Program) := Program.loop (.nonempty 13) (.seq p (.op (.pop 13)))

theorem rows_run (hp : Reads c f p) (xs : List α) (w : Bits) (s : State)
    (h : s.reg 0 = xs.flatMap c.put ++ w) (hs : Clear s) (h₁₃ : s.reg 13 = ones xs.length) :
    RunsTo (rows p) s (((s.set 0 w).set 12
      ((source (xs.map f)).reverse ++ s.reg 12)).set 13 [])
      (70*(n+1)^2*xs.length + 1) := by
  induction xs generalizing s with
  | nil =>
    change s.reg 0 = w at h
    change s.reg 13 = [] at h₁₃
    simp only [List.map_nil,show source ([] : List (Table n)) = [] from rfl,
      List.reverse_nil,List.nil_append,State.set_eq _ h,State.set_eq _ h₁₃,State.set_id,
      List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,h₁₃])).within
  | cons a xs ih =>
    rw [List.flatMap_cons,List.append_assoc] at h
    rw [List.length_cons,ones_succ] at h₁₃
    have hr := (hp a _ s h hs).seq (Executes.op _ (.pop 13)).within
    simp (disch := decide) only [Op.apply,Op.cost,State.set_other,h₁₃,List.tail_cons] at hr
    have ht := (((hs.move (i := 0) (by decide) (xs.flatMap c.put ++ w)).move (i := 12)
      (by decide) (((Codec.permutation n).put (f a)).reverse ++ s.reg 12)).move
      (i := 13) (by decide) (ones xs.length))
    have he := RunsTo.loop_step (b := .nonempty 13) (by simp [Test.eval,h₁₃]) hr
      (ih _ (by simp) ht (State.set_here ..))
    simp (disch := decide) only [set_order,State.set_here,State.set_other,State.set_set] at he
    rw [source,List.map_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,
      List.length_cons,Nat.mul_succ]
    exact he.mono (by have : 0 < (n+1)^2 := by positivity
                      omega)

def batch (p : Program) := Program.seq (readUnary 0 13) (.seq (copy 13 14 4) (rows p))

theorem batch_run (hp : Reads c f p) (xs : List α) (w : Bits) (s : State)
    (h : s.reg 0 = c.list.put xs ++ w) (hs : Clear s) (h₁₃ : s.reg 13 = []) :
    RunsTo (batch p) s (((s.set 0 w).set 12
      ((source (xs.map f)).reverse ++ s.reg 12)).set 14 (ones xs.length ++ s.reg 14))
      (90*(n+1)^2*xs.length+10) := by
  change s.reg 0 = (Codec.nat.put xs.length ++ xs.flatMap c.put) ++ w at h
  rw [List.append_assoc] at h
  have hr := readUnary_exec s (show 0 ≠ 13 by decide) _ _ h
  rw [h₁₃,List.append_nil] at hr
  let t := (s.set 0 (xs.flatMap c.put ++ w)).set 13 (ones xs.length)
  have hc := copy_exec t (show 13 ≠ 14 by decide) (show 13 ≠ 4 by decide) (by decide) hs.h₄
  rw [show t.reg 13 = ones xs.length from rfl,ones_length] at hc
  have ht := ((hs.move (i := 0) (by decide) (xs.flatMap c.put ++ w)).move (i := 13)
    (by decide) (ones xs.length)).move (i := 14) (by decide) (ones xs.length ++ s.reg 14)
  have he := hr.within.seq (hc.within.seq (rows_run hp xs w _ (by simp [t]) ht (by simp [t])))
  simp (disch := decide) only [t,set_order,State.set_set,State.set_other] at he
  rw [State.swap_set _ (show 13 ≠ 12 by decide), State.set_set,
    State.set_eq _ (show ((s.set 0 w).set 12
      ((source (xs.map f)).reverse ++ s.reg 12)).reg 13 = [] from h₁₃)] at he
  apply he.mono
  ring_nf
  omega

end GI.RAM.FrameTable.Promotion
