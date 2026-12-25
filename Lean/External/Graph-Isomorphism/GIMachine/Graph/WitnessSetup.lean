module

public import GIMachine.Graph.PairCheck

@[expose] public section

/-!
# Preparing a graph pair and an arbitrary candidate map

The machine consumes both adjacency records. It saves suffixes starting
at each row table, so selecting a row requires no offset oracle.
-/

namespace GI.RAM.Witness

variable {n : Nat} (r t : Rows n) (f : Fin n → Fin n)

def setup : Program :=
  .seq (readUnary 0 7)
    (.seq (copy 0 14 6)
      (.seq Degree.graph
        (.seq (copy 0 15 6) (.seq Degree.graph (clear 1)))))

def initial : State :=
  (((State.initial (candidate f)).set 7 (ones n)).set 14 (left r t f)).set 15 (right t f)

theorem initial_data (hr : ∀ i, (r i).length ≤ n) (ht : ∀ i, (t i).length ≤ n) :
    Data (initial r t f) r t f :=
  ⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩, rfl,rfl,rfl,rfl,hr,ht⟩

def setupCost (n len : Nat) := 72*len + 6*n + 15

theorem setup_spec (hr : ∀ i, (r i).length ≤ n) (ht : ∀ i, (t i).length ≤ n) :
    RunsTo setup (State.initial (wire r t f)) (initial r t f) (setupCost n (wire r t f).length) := by
  let s := State.initial (wire r t f)
  have order := readUnary_exec s (show 0 ≠ 7 by decide) n (left r t f)
    (by change wire r t f = _; rw [wire_eq])
  rw [show s.reg 7 = [] from rfl, List.append_nil] at order
  let a := (s.set 0 (left r t f)).set 7 (ones n)
  have cp := copy_exec a (i := 0) (j := 14) (k := 6) (by decide) (by decide) (by decide) rfl
  rw [show a.reg 14 = [] from rfl, show a.reg 0 = left r t f from rfl, List.append_nil] at cp
  let b := a.set 14 (left r t f)
  have g := Degree.graph_exec b r (right t f) 0 rfl rfl rfl ⟨rfl,rfl,rfl⟩
  rw [Nat.max_zero] at g
  let c := (b.set 0 (right t f)).set 1 (ones r.degree)
  have cq := copy_exec c (i := 0) (j := 15) (k := 6) (by decide) (by decide) (by decide) rfl
  rw [show c.reg 15 = [] from rfl, show c.reg 0 = right t f from rfl, List.append_nil] at cq
  let d := c.set 15 (right t f)
  have h := Degree.graph_exec d t (candidate f) r.degree rfl rfl rfl ⟨rfl,rfl,rfl⟩
  let e := (d.set 0 (candidate f)).set 1 (ones (max t.degree r.degree))
  have endState : e.set 1 [] = initial r t f := by
    simp [e, d, c, b, a, s, initial, State.initial, State.set, funext_iff]
    intro i
    split_ifs <;> first | rfl | omega
  have finish := clear_exec e 1 _ (State.set_here ..)
  rw [endState, ones_length] at finish
  have exec := order.within.seq (cp.within.seq (g.seq (cq.within.seq (h.seq finish.within))))
  have rh : r.degree ≤ n := Finset.sup_le fun i _ => hr i
  have th : t.degree ≤ n := Finset.sup_le fun i _ => ht i
  apply exec.mono
  simp only [setupCost, wire_eq, left, right, List.length_append]
  omega

end GI.RAM.Witness
