module

public import GIMachine.First.Return.Scan
public import GIMachine.First.Request.Restore

@[expose] public section

/-!
# Returning a counted list of paired generators

The reverse stack contains entire paired records. A single transfer
and the unary length field give the graph output encoding.
-/

namespace GI.RAM.First.Return

open Window

variable {p x : ℕ} (ys : List (Window.Table p × Window.Table x))

def result := Codec.nat.put ys.length ++ Request.pairs ys

theorem pair_length (g : Window.Table p × Window.Table x) :
    (Request.pairBits g).length ≤ 2*(p+x+1)^2 := by
  rw [Request.pairBits,List.length_append]
  refine (Nat.add_le_add (table_length g.1) (table_length g.2)).trans ?_
  ring_nf
  omega

theorem pairs_length :
    (Request.pairs ys).length ≤ ys.length * (2*(p+x+1)^2) := by
  induction ys with
  | nil => simp [Request.pairs]
  | cons g ys ih =>
    rw [Request.pairs,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm]
    exact Nat.add_le_add ih (pair_length g)

theorem result_length :
    (result ys).length ≤ ys.length + 1 + ys.length * (2*(p+x+1)^2) := by
  rw [result,List.length_append,Codec.nat_length]
  exact Nat.add_le_add_left (pairs_length ys) _

theorem finish_run (s : State) (h₇ : s.reg 7 = []) (h₈ : s.reg 8 = []) :
    RunsTo finishGens ((s.set 7 (Request.pairs ys).reverse).set 8 (ones ys.length))
      (s.set 1 (result ys ++ s.reg 1))
      (15*(p+x+1)^2 * ys.length + 5) := by
  let t := (s.set 7 (Request.pairs ys).reverse).set 8 (ones ys.length)
  have he := (transfer_exec t (show 7 ≠ 1 by decide) (Request.pairs ys).reverse (by simp [t])).seq
    (prependUnary_exec _ (show 8 ≠ 1 by decide) ys.length (by simp [t]))
  simp (disch := decide) only [t,List.reverse_reverse,List.length_reverse,set_order,
    State.set_set,State.set_here,State.set_other] at he
  rw [State.set_eq _ h₇,State.swap_set _ (show 1 ≠ 8 by decide),State.set_set,
    State.set_set,State.set_eq _ h₈] at he
  rw [result,List.append_assoc]
  refine he.within.mono ?_
  have hl := pairs_length ys
  ring_nf at hl ⊢
  omega

def read := Program.seq scan finishGens

theorem read_run (s : State) (w : Bits) (h : s.reg 0 = Request.packed ys ++ w) (hd : ready s) :
    RunsTo read s ((s.set 0 w).set 1 (result ys ++ s.reg 1))
      (555*(p+x+1)^3 * ys.length + 32) := by
  have hr := (scan_run ys w s h hd).seq (finish_run ys _ hd.2.1 hd.2.2)
  rw [State.set_other _ (show 1 ≠ 0 by decide)] at hr
  refine hr.mono ?_
  ring_nf
  omega

def decode := Program.seq read Request.move

def decodeCost (p x l : ℕ) := 600*(p+x+1)^3*l + 50

theorem decode_run (s : State) (he : low s) :
    RunsTo decode (s.set 0 (Request.packed ys)) (s.set 0 (result ys)) (decodeCost p x ys.length) := by
  have hd : ready s :=
    ⟨⟨⟨⟨he 2 (by decide),he 3 (by decide),he 4 (by decide)⟩,he 5 (by decide)⟩,
      he 6 (by decide)⟩,he 7 (by decide),he 8 (by decide)⟩
  have hr := read_run ys (s.set 0 (Request.packed ys)) [] (by simp) hd
  rw [State.set_set,State.set_eq _ (he 0 (by decide)),State.set_other _ (show 1 ≠ 0 by decide),
    he 1 (by decide),List.append_nil] at hr
  refine (hr.seq (Request.move_run s _ (he 0 (by decide)) (he 1 (by decide))
    (he 29 (by decide)))).mono ?_
  have hl := result_length ys
  unfold decodeCost
  ring_nf at hl ⊢
  omega

end GI.RAM.First.Return
