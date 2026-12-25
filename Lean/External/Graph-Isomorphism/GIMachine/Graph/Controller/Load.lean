module

public import GIMachine.Graph.Controller.Prepare
public import GIMachine.Graph.Controller.Matrix
public import GIMachine.Graph.WitnessSetup

@[expose] public section

/-!
# Loading the two row tables for repeated searches

Register 7 records the order. Register 14 begins at the first graph
and register 15 at the second. The previously computed degree remains
readable in a separate register throughout the procedure.
-/

namespace GI.RAM.GraphControl

variable {n deg : ℕ} {r t : Rows n} {G H : SimpleGraph (Fin n)}

def leftRows (r t : Rows n) := (Codec.rows n).put r ++ (Codec.rows n).put t
def rightRows (t : Rows n) := (Codec.rows n).put t

def loaded (deg : ℕ) (r t : Rows n) : State :=
  ((((State.initial []).set deg (Codec.nat.put (internalDegree r t))).set 7 (ones n)).set 14
    (leftRows r t)).set 15 (rightRows t)

theorem loaded_empty (hd : 22 ≤ deg) {j : ℕ} (hj : j < 22)
    (h₇ : j ≠ 7) (h₁₄ : j ≠ 14) (h₁₅ : j ≠ 15) :
    (loaded deg r t).reg j = [] := by
  simp [loaded, State.initial, h₇, h₁₄, h₁₅, show j ≠ deg by omega]

theorem load_run (hd : 22 ≤ deg) (hr : Presents r G) (ht : Presents t H) :
    RunsTo Witness.setup (start deg r t) (loaded deg r t)
      (Witness.setupCost n (encodeInput r t).length) := by
  let s := start deg r t
  have empty (j : ℕ) (hj : 0 < j) (hm : j < 22) : s.reg j = [] := by
    simp [s,start,State.initial,show j ≠ deg by omega, Nat.ne_of_gt hj]
  have order := readUnary_exec s (show 0 ≠ 7 by decide) n (leftRows r t)
    (by rw [show s.reg 0 = encodeInput r t by simp [s,start,State.initial,show 0 ≠ deg by omega]]; rfl)
  rw [empty 7 (by decide) (by decide), List.append_nil] at order
  let a := (s.set 0 (leftRows r t)).set 7 (ones n)
  have ae (j : ℕ) (hj : 0 < j) (hm : j < 22) (h : j ≠ 7) :
      a.reg j = [] := by simp [a,h,Nat.ne_of_gt hj, empty j hj hm]
  have cp := copy_exec a (i := 0) (j := 14) (k := 6) (by decide) (by decide) (by decide)
    (ae _ (by decide) (by decide) (by decide))
  rw [ae 14 (by decide) (by decide) (by decide), show a.reg 0 = leftRows r t from rfl,
    List.append_nil] at cp
  let b := a.set 14 (leftRows r t)
  have be (j : ℕ) (hj : 0 < j) (hm : j < 7) :
      b.reg j = [] := by simp [b,show j ≠ 14 by omega,ae j hj (by omega) (by omega)]
  have g := Degree.graph_exec b r (rightRows t) 0 rfl (be 1 (by decide) (by decide))
    (be 2 (by decide) (by decide))
    ⟨be 3 (by decide) (by decide), be 4 (by decide) (by decide), be 5 (by decide) (by decide)⟩
  rw [Nat.max_zero] at g
  let c := (b.set 0 (rightRows t)).set 1 (ones r.degree)
  have cq := copy_exec c (i := 0) (j := 15) (k := 6) (by decide) (by decide) (by decide)
    (by simp [c, be 6 (by decide) (by decide)])
  rw [show c.reg 15 = [] by simp [c,b,ae 15 (by decide) (by decide) (by decide)],
    show c.reg 0 = rightRows t from rfl, List.append_nil] at cq
  let u := c.set 15 (rightRows t)
  have ue (j : ℕ) (hj : 1 < j) (hm : j < 7) :
      u.reg j = [] := by
    simp [u,c, show j ≠ 15 by omega, show j ≠ 1 by omega, show j ≠ 0 by omega,
      be j (by omega) hm]
  have h := Degree.graph_exec u t [] r.degree
    (by change rightRows t = _; rw [List.append_nil]; rfl) rfl
    (ue 2 (by decide) (by decide))
    ⟨ue 3 (by decide) (by decide), ue 4 (by decide) (by decide), ue 5 (by decide) (by decide)⟩
  let e := (u.set 0 []).set 1 (ones (max t.degree r.degree))
  have endState : e.set 1 [] = loaded deg r t := by
    simp [e, u, c, b, a, s, loaded, start, State.initial, State.set, funext_iff]
    intro i
    split_ifs <;> first | rfl | omega
  have finish := clear_exec e 1 _ (State.set_here ..)
  rw [endState, ones_length] at finish
  have exec := order.within.seq (cp.within.seq (g.seq (cq.within.seq (h.seq finish.within))))
  have rh : r.degree ≤ n := Finset.sup_le fun i _ => by simpa using (hr i).1.length_le_card
  have th : t.degree ≤ n := Finset.sup_le fun i _ => by simpa using (ht i).1.length_le_card
  apply exec.mono
  simp only [Witness.setupCost, input_length_eq, leftRows, rightRows, List.length_append]
  omega

end GI.RAM.GraphControl
