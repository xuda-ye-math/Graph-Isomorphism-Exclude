module

public import GIMachine.Graph.SelectRow

@[expose] public section

/-!
# An adjacency gate on ordered lists

The row table is read only, and any following records are preserved.
The gate operates on ordinary one-based labels in the two key registers.
-/

namespace GI.RAM.Gate

open Degree

structure Space (s : State) : Prop extends Scratch s where
  source : s.reg 11 = []
  length : s.reg 12 = []
  index : s.reg 13 = []
  value : s.reg 16 = []

theorem Space.set {s : State} (h : Space s) {i : Nat} (hi : i = 2 ∨ i = 3 ∨ i = 9 ∨ i = 10)
    (w : Bits) : Space (s.set i w) :=
  ⟨h.toScratch.set (by unfold external; omega) _,
   (State.set_other _ (by omega) _).trans h.source,
   (State.set_other _ (by omega) _).trans h.length,
   (State.set_other _ (by omega) _).trans h.index,
   (State.set_other _ (by omega) _).trans h.value⟩

def releaseRow : Program := .seq (clear 11) (clear 12)

def adjacent (table key target : Nat) : Gate :=
  around (selectRow table key) releaseRow (contains target)

def adjacencyCost (n len : Nat) := 57*len + 43 + containsCost n len

variable {n len table key target : Nat} {s : State} {r : Rows n} {x y : Fin n}

theorem releaseRow_exec (hs : Space s) (row : List (Fin n)) (tail : Bits)
    (hl : (rowCode row ++ tail).length ≤ len) :
    RunsTo releaseRow (selected s row tail) s (4*len + 3) := by
  have h := (clear_exec (selected s row tail) 11 (rowCode row ++ tail) (by simp [selected])).seq
    (clear_exec _ 12 (ones row.length) (by simp [selected]))
  simp [selected, State.swap_set _ (show 12 ≠ 11 by decide),
    s.set_eq hs.source, s.set_eq hs.length] at h
  apply h.within.mono
  rw [List.length_append, rowCode_length] at hl
  rw [rowCode_length]
  omega

theorem adjacent_spec (hs : Space s) (ht : table = 14 ∨ table = 15)
    (hk : key = 2 ∨ key = 9) (hj : target = 3 ∨ target = 10)
    (hx : s.reg key = ones (x.val+1)) (hy : s.reg target = ones (y.val+1))
    (tail : Bits) (hi : s.reg table = (Codec.rows n).put r ++ tail)
    (hl : (s.reg table).length ≤ len) (hr : (r x).length ≤ n) :
    Holds (adjacent table key target) s (decide (y ∈ r x)) (adjacencyCost n len) := by
  obtain ⟨rest, hlen, prepare⟩ :=
    selectRow_exec r x tail ht hk hi hx hs.source hs.length hs.toScratch hl
  let u := selected s (r x) rest
  have hu : Scratch u := (hs.toScratch.set (i := 11) (by unfold external; omega) _).set
    (i := 12) (by unfold external; omega) _
  have good := contains_spec (s := u) (y := y) (row := r x) hu hj
    (by simp [u, selected, show target ≠ 11 by omega, show target ≠ 12 by omega, hy])
    rest (by simp [u, selected]) (State.set_here ..) (by simp [u, selected, hs.index])
    (by simp [u, selected, hs.value]) (by simpa [u, selected] using hlen) hr
  exact (Holds.around prepare good (releaseRow_exec hs _ _ hlen)).mono
    (by unfold adjacencyCost; omega)

end GI.RAM.Gate
