module

public import GIMachine.Graph.Contains

@[expose] public section

/-!
# Sequential row addressing

Removing one row costs at most eight operations per bit, independent
of all later rows. The counter selects a row in its original table.
-/

namespace GI.RAM.Gate

open Degree

variable {n : Nat}

def advance : Program := .seq (readUnary 11 4) (skipFields 11 4)

def seek : Program := .loop (.nonempty 12) (.seq advance (.op (.pop 12)))

theorem advance_exec (s : State) (row : List (Fin n)) (tail : Bits)
    (hi : s.reg 11 = rowCode row ++ tail) (hc : s.reg 4 = []) :
    Executes advance s (s.set 11 tail)
      (8 * row.length + 2 * (fields (labels row)).length + 5) := by
  rw [rowCode_eq, List.append_assoc] at hi
  have h := readUnary_exec s (show 11 ≠ 4 by decide) row.length _ hi
  rw [hc, List.append_nil] at h
  have e := h.seq (skipFields_exec _ (show 11 ≠ 4 by decide) (labels row) tail
    (by simp) (by simp [labels]))
  simp only [State.swap_set _ (show 11 ≠ 4 by decide), State.set_set, s.set_eq hc,
    labels, List.length_map] at e
  rw [show 8 * row.length + 2 * (fields (labels row)).length + 5 =
      1 + (4 * row.length + 3) + (2 * (fields (labels row)).length + 4 * row.length + 1) by omega]
  exact e

theorem seek_exec (s : State) (rows : List (List (Fin n))) (tail : Bits)
    (hi : s.reg 11 = payload rows ++ tail) (hc : s.reg 4 = []) (hk : s.reg 12 = ones rows.length) :
    RunsTo seek s ((s.set 11 tail).set 12 []) (8 * (payload rows).length + 1) := by
  induction rows generalizing s with
  | nil =>
    change s.reg 11 = tail at hi
    change s.reg 12 = [] at hk
    rw [s.set_eq hi, s.set_eq hk]
    exact (Executes.loop_stop (s := s) (b := .nonempty 12)
      (p := .seq advance (.op (.pop 12))) (by simp [Test.eval, hk])).within
  | cons row rows ih =>
    have eq : payload (row::rows) = rowCode row ++ payload rows := rfl
    rw [eq, List.append_assoc] at hi
    rw [List.length_cons, ones_succ] at hk
    have h := advance_exec s row _ hi hc
    have pop := h.seq (Executes.op _ (.pop 12))
    simp [Op.apply, Op.cost, hk] at pop
    let t := (s.set 11 (payload rows ++ tail)).set 12 (ones rows.length)
    have rest := ih t (by simp [t]) (by simp [t, hc]) (State.set_here ..)
    have e := RunsTo.loop_step (b := .nonempty 12) (by simp [Test.eval, hk]) pop.within rest
    simp only [t, State.swap_set _ (show 12 ≠ 11 by decide), State.set_set] at e
    exact e.mono (by rw [eq, List.length_append, rowCode_length]; omega)

theorem rows_at (r : Rows n) (x : Fin n) (tail : Bits) :
    ∃ (rows : List (List (Fin n))) (rest : Bits), rows.length = x.val ∧
      (Codec.rows n).put r ++ tail =
        Codec.nat.put n ++ (payload rows ++ (rowCode (r x) ++ rest)) := by
  let xs := List.ofFn r
  have hx : x.val < xs.length := by simp [xs]
  have eq := congrArg (@payload n) (List.take_append_drop x.val xs)
  rw [List.drop_eq_getElem_cons hx] at eq
  refine ⟨xs.take x.val, payload (xs.drop (x.val+1)) ++ tail, List.length_take_of_le hx.le, ?_⟩
  rw [rows_eq, List.append_assoc, ← eq]
  simp [payload, xs]

end GI.RAM.Gate
