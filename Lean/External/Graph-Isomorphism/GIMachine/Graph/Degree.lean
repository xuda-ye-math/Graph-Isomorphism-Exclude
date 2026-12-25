module

public import GIMachine.Graph.Rows

@[expose] public section

/-!
# Computing the degree used by the reduction

The two possible floors are zero and five. A single scan consumes all
ordered rows. Neither the order nor the degree is taken from a proof.
-/

namespace GI.RAM

def literal (i : Nat) : Bits → Program
  | [] => .skip
  | b :: w => .seq (literal i w) (.op (.push i b))

theorem literal_exec (i : Nat) (w : Bits) (s : State) :
    Executes (literal i w) s (s.set i (w ++ s.reg i)) (2*w.length+1) := by
  induction w with
  | nil =>
    rw [List.nil_append, State.set_id]
    exact Executes.skip _
  | cons b w ih =>
    have e := ih.seq (Executes.op _ (.push i b))
    simp only [Op.apply, Op.cost, State.set_here, State.set_set] at e
    rw [List.length_cons, List.cons_append, show 2*(w.length+1)+1 = 1+(2*w.length+1)+1 by omega]
    exact e

namespace Degree

variable {n : Nat}

def both := Program.seq graph graph

theorem both_exec (s : State) (r t : Rows n) (tail : Bits) (a : Nat)
    (hi : s.reg 0 = (Codec.rowPair n).put (r,t) ++ tail) (ha : s.reg 1 = ones a)
    (hn : s.reg 2 = []) (hc : Clean s) :
    RunsTo both s ((s.set 0 tail).set 1 (ones (max a (actualDegree r t))))
      (1 + 46 * ((Codec.rowPair n).put (r,t)).length) := by
  have split : (Codec.rowPair n).put (r,t) = (Codec.rows n).put r ++ (Codec.rows n).put t := rfl
  rw [split, List.append_assoc] at hi
  let u := (s.set 0 ((Codec.rows n).put t ++ tail)).set 1 (ones (max r.degree a))
  have left := graph_exec s r _ _ hi ha hn hc
  have right := graph_exec u t tail (max r.degree a) (by simp [u]) (by simp [u])
    (by simp [u, hn]) ⟨by simp [u, hc.r3], by simp [u, hc.r4], by simp [u, hc.r5]⟩
  have h := left.seq right
  have mx : max t.degree (max r.degree a) = max a (actualDegree r t) := by
    unfold actualDegree
    omega
  simp only [u, mx, State.swap_set _ (show 1 ≠ 0 by decide), State.set_set] at h
  exact h.mono (by rw [split, List.length_append]; omega)

def scanInput (base : Nat) : Program :=
  .seq (literal 1 (ones base)) (.seq (skipUnary 0) both)

theorem scanInput_exec (base : Nat) (r t : Rows n) :
    RunsTo (scanInput base) (State.initial (encodeInput r t))
      ((State.initial []).set 1 (ones (max base (actualDegree r t))))
      (46 * (encodeInput r t).length + 2*base) := by
  let s := State.initial (encodeInput r t)
  have init := literal_exec 1 (ones base) s
  rw [show s.reg 1 = [] from rfl, List.append_nil, ones_length] at init
  have header := skipUnary_exec (s.set 1 (ones base)) (i := 0) n
    ((Codec.rowPair n).put (r,t)) rfl
  let u := (s.set 1 (ones base)).set 0 ((Codec.rowPair n).put (r,t))
  have scan := both_exec u r t [] base (by simp [u]) rfl rfl ⟨rfl,rfl,rfl⟩
  have h := init.within.seq (header.within.seq scan)
  have zero : s.set 0 [] = State.initial [] := by
    simp [s, State.initial, State.set, funext_iff]
    intro i h hi
    exact (h hi).elim
  simp only [u, State.set_set, State.swap_set _ (show 1 ≠ 0 by decide), zero] at h
  exact h.mono (by rw [encodeInput, List.length_append, Codec.nat_length]; omega)

def encodeCounter : Program := .seq (transfer 1 2) (prependUnary 2 1)

theorem encodeCounter_exec (s : State) (a : Nat) (ha : s.reg 1 = ones a) (h2 : s.reg 2 = []) :
    Executes encodeCounter s (s.set 1 (Codec.nat.put a)) (10*a + 5) := by
  have t := transfer_exec s (show 1 ≠ 2 by decide) _ ha
  rw [ones_length, h2, ones_reverse, List.append_nil] at t
  have e := t.seq (prependUnary_exec _ (show 2 ≠ 1 by decide) a (State.set_here ..))
  simp [State.swap_set _ (show 1 ≠ 2 by decide), s.set_eq h2] at e
  rw [show 10*a+5 = 1 + (5*a+1) + (5*a+3) by omega]
  exact e

def program (base : Nat) := Program.seq (scanInput base) encodeCounter

theorem degree_run (r t : Rows n) (base : Nat) (hb : base ≤ 5) :
    RunsIn (program base) (encodeInput r t) (Codec.nat.put (max base (actualDegree r t)))
      (58 * (encodeInput r t).length + 72) := by
  have scan := scanInput_exec base r t
  have e := scan.seq (encodeCounter_exec _ (max base (actualDegree r t)) (State.set_here ..) rfl).within
  have length_degree (u : Rows n) : u.degree ≤ ((Codec.rows n).put u).length := by
    rw [rows_eq, List.length_append]
    apply le_trans _ (Nat.le_add_left _ _)
    rw [← longest_ofFn]
    generalize List.ofFn u = xs
    induction xs with
    | nil => simp [longest, payload]
    | cons x xs ih =>
      rw [longest, show payload (x::xs) = rowCode x ++ payload xs from rfl,
        List.length_append, rowCode_length]
      omega
  refine e.application (State.set_here ..) ?_
  rw [Codec.nat_length, input_length_eq]
  have := length_degree r
  have := length_degree t
  unfold actualDegree
  omega

theorem actual_run (r t : Rows n) :
    RunsIn (program 0) (encodeInput r t) (Codec.nat.put (actualDegree r t))
      (58 * (encodeInput r t).length + 72) := by
  simpa using degree_run r t 0 (by decide)

theorem internal_run (r t : Rows n) :
    RunsIn (program 5) (encodeInput r t) (Codec.nat.put (internalDegree r t))
      (58 * (encodeInput r t).length + 72) :=
  degree_run r t 5 le_rfl

end Degree
end GI.RAM
