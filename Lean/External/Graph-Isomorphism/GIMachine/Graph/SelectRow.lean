module

public import GIMachine.Graph.Seek

@[expose] public section

/-!
# Selecting a row and retaining its length

The table and its index remain unchanged. Registers 11 and 12 receive
the requested suffix and its first unary field. The time bound also
charges the discarded part of the copied table.
-/

namespace GI.RAM.Gate

open Degree

def readLength : Program :=
  .seq (copy 11 4 6) (.seq (readUnary 4 12) (clear 4))

theorem readLength_exec (s : State) (a : Nat) (rest : Bits)
    (hi : s.reg 11 = Codec.nat.put a ++ rest) (he : s.reg 12 = []) (hc : Scratch s) :
    RunsTo readLength s (s.set 12 (ones a)) (17 * (s.reg 11).length + 9) := by
  have h := copy_exec s (i := 11) (j := 4) (k := 6)
    (by decide) (by decide) (by decide) hc.spare
  rw [hc.first, List.append_nil] at h
  have r := readUnary_exec (s.set 4 (s.reg 11)) (show 4 ≠ 12 by decide) a rest (by simp [hi])
  rw [show (s.set 4 (s.reg 11)).reg 12 = [] by simp [he], List.append_nil] at r
  have e := h.seq (r.seq (clear_exec _ 4 rest (by simp)))
  simp only [State.swap_set _ (show 12 ≠ 4 by decide), State.set_set, s.set_eq hc.first] at e
  exact e.within.mono (by rw [hi, List.length_append, Codec.nat_length]; omega)

def copyIndex (key : Nat) := Program.seq (copy key 12 6) (.op (.pop 12))

theorem copyIndex_exec (s : State) {key x : Nat} (hkey : key = 2 ∨ key = 9)
    (hi : s.reg key = ones (x+1)) (he : s.reg 12 = []) (h6 : s.reg 6 = []) :
    Executes (copyIndex key) s (s.set 12 (ones x)) (13*x+18) := by
  have cp := copy_exec s (i := key) (j := 12) (k := 6)
    (by omega) (by omega) (by decide) h6
  rw [hi, he, List.append_nil, ones_length] at cp
  have e := cp.seq (Executes.op _ (.pop 12))
  simp only [Op.apply, Op.cost, State.set_here, ones_succ, List.tail_cons, State.set_set] at e
  rw [show 13*x+18 = 1+(13*(x+1)+3)+1 by omega]
  exact e

def selectRow (table key : Nat) : Program :=
  .seq (copy table 11 6) (.seq (skipUnary 11) (.seq (copyIndex key) (.seq seek readLength)))

def selected {n : Nat} (s : State) (row : List (Fin n)) (tail : Bits) : State :=
  (s.set 11 (rowCode row ++ tail)).set 12 (ones row.length)

variable {n len table key : Nat} {s : State}

theorem selectRow_exec (r : Rows n) (x : Fin n) (tail : Bits)
    (ht : table = 14 ∨ table = 15) (hk : key = 2 ∨ key = 9)
    (hi : s.reg table = (Codec.rows n).put r ++ tail)
    (hx : s.reg key = ones (x.val+1)) (he : s.reg 11 = []) (hz : s.reg 12 = [])
    (hc : Scratch s) (hl : (s.reg table).length ≤ len) :
    ∃ rest, (rowCode (r x) ++ rest).length ≤ len ∧
      RunsTo (selectRow table key) s (selected s (r x) rest) (53*len + 38) := by
  obtain ⟨front, rest, size, eq⟩ := rows_at r x tail
  let body := rowCode (r x) ++ rest
  let source := payload front ++ body
  have hlen : n+1 + ((payload front).length + body.length) ≤ len := by
    rw [hi, eq, List.length_append, Codec.nat_length, List.length_append] at hl
    exact hl
  have cp := copy_exec s (i := table) (j := 11) (k := 6) (by omega) (by omega) (by decide) hc.spare
  rw [he, List.append_nil] at cp
  have header := skipUnary_exec (s.set 11 (s.reg table)) (i := 11) n source
    ((State.set_here ..).trans (hi.trans eq))
  rw [State.set_set] at header
  let t := s.set 11 source
  have idx := copyIndex_exec t hk (x := x.val)
    (by simp [t, show key ≠ 11 by omega, hx]) (by simp [t,hz]) (by simp [t,hc.spare])
  have scan := seek_exec (t.set 12 (ones x.val)) front body
    (by simp [t, source]) (by simp [t,hc.first]) (by simp [size])
  simp only [t, State.swap_set _ (show 12 ≠ 11 by decide), State.set_set] at scan
  rw [State.swap_set _ (show 11 ≠ 12 by decide) body [], s.set_eq hz] at scan
  have read := readLength_exec (s.set 11 body) (r x).length (fields (labels (r x)) ++ rest)
    (by simp [body, rowCode_eq]) (by simp [hz]) (hc.set (by unfold external; omega) _)
  rw [State.set_here] at read
  refine ⟨rest, show body.length ≤ len by omega, ?_⟩
  exact (cp.within.seq (header.within.seq (idx.within.seq (scan.seq read)))).mono (by omega)

end GI.RAM.Gate
