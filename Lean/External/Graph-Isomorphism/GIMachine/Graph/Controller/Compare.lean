module

public import GIMachine.Graph.Controller.Vector
public import GIMachine.Gate.Field

@[expose] public section

/-!
# Read-only comparison of counters and vector fields

The smaller-or-equal test copies both inputs and cancels the right
counter against the left. It restores registers 4 through 6 on exit.
-/

namespace GI.RAM.GraphControl

open Gate

variable {s : State} {i j a b n cap table key dst fee : ℕ}

def reduceCounters (i j : ℕ) : Program :=
  .seq (copy i 4 6) (.seq (copy j 5 6) (cancel 5 4))

def leq (i j : ℕ) : Gate :=
  around (reduceCounters i j) (clear 4) (.branch (.empty 4))

def leqFee (cap : ℕ) := 32*cap+13

theorem reduceCounters_exec (hc : Scratch s) (hi : external i) (hj : external j)
    (ha : s.reg i = ones a) (hb : s.reg j = ones b) :
    Executes (reduceCounters i j) s (s.set 4 (ones (a-b))) (13*a+17*b+9) := by
  unfold external at hi hj
  have left := copy_exec s (i := i) (j := 4) (k := 6)
    (by omega) (by omega) (by decide) hc.spare
  rw [ha,hc.first,List.append_nil,ones_length] at left
  let t := s.set 4 (ones a)
  have right := copy_exec t (i := j) (j := 5) (k := 6)
    (by omega) (by omega) (by decide) (by simp [t,hc.spare])
  rw [show t.reg j = ones b by simp [t,show j ≠ 4 by omega,hb],
    show t.reg 5 = [] by simp [t,hc.second],List.append_nil,ones_length] at right
  have e := left.seq (right.seq (cancel_exec _ (show 5 ≠ 4 by decide) b rfl))
  have empty : t.reg 5 = [] := by simp [t,hc.second]
  rw [State.set_set,t.set_eq empty,State.set_other _ (show 4 ≠ 5 by decide),
    show t.reg 4 = ones a from rfl,ones_drop] at e
  unfold t at e
  rw [State.set_set] at e
  rw [show 13*a+17*b+9 = 1+(13*a+3)+(1+(13*b+3)+(4*b+1)) by omega]
  exact e

theorem leq_spec (hc : Scratch s) (hi : external i) (hj : external j)
    (ha : s.reg i = ones a) (hb : s.reg j = ones b) (h₁ : a ≤ cap) (h₂ : b ≤ cap) :
    Holds (leq i j) s (decide (a ≤ b)) (leqFee cap) := by
  have test : Holds (.branch (.empty 4)) (s.set 4 (ones (a-b))) (decide (a ≤ b)) 1 := by
    intro yes no t k tail
    have e : (Test.empty 4).eval (s.set 4 (ones (a-b))) = decide (a ≤ b) := by
      rw [Bool.eq_iff_iff]
      simp only [Test.eval, State.set_here, List.isEmpty_iff_length_eq_zero, ones_length,
        Nat.sub_eq_zero_iff_le, decide_eq_true_eq]
    obtain ⟨_,run,price⟩ := tail
    exact ⟨_,.branch (by rw [e]; exact run),by omega⟩
  have done := clear_exec (s.set 4 (ones (a-b))) 4 _ (State.set_here ..)
  rw [State.set_set, s.set_eq hc.first,ones_length] at done
  exact (Holds.around (reduceCounters_exec hc hi hj ha hb).within test done.within).mono
    (by unfold leqFee; omega)

def vectorBound (n cap : ℕ) := n+1+n*(cap+1)

theorem vector_bound (v : Fin n → ℕ) (h : ∀ i, v i ≤ cap) :
    ((Codec.nat.vector n).put v).length ≤ vectorBound n cap :=
  Codec.nat.vector_length_le v (cap+1) (fun i => by rw [Codec.nat_length]; exact Nat.add_le_add_right (h i) _)

theorem nat_field (v : Fin n → ℕ) (x : Fin n) :
    ∃ front tail, front.length = x.val + 1 ∧
      (Codec.nat.vector n).put v = fields front ++ (Codec.nat.put (v x) ++ tail) := by
  have hi : x.val+1 < (n :: List.ofFn v).length := by simp
  obtain ⟨xs,w,eq,e⟩ := fields_at _ _ hi
  have same : (Codec.nat.vector n).put v = fields (n :: List.ofFn v) := by
    change Codec.nat.put (List.ofFn v).length ++ _ = _
    rw [List.length_ofFn]
    rfl
  refine ⟨xs,w,eq,?_⟩
  rw [same,e]
  simp

def vectorAccessFee (n cap : ℕ) := fieldFee (vectorBound n cap) n cap

theorem withVector {g : Gate} {answer : Bool} (hc : Scratch s)
    (ht : external table) (hk : external key) (hd : external dst)
    (htd : table ≠ dst) (hkd : key ≠ dst) (empty : s.reg dst = [])
    (v : Fin n → ℕ) (hv : ∀ i, v i ≤ cap) (x : Fin n)
    (reg : s.reg table = (Codec.nat.vector n).put v) (index : s.reg key = ones (x.val+1))
    (next : Holds g (s.set dst (ones (v x))) answer fee) :
    Holds (withField table key dst g) s answer (vectorAccessFee n cap + fee) := by
  obtain ⟨front,tail,hf,eq⟩ := nat_field v x
  have h := holds_withField hc ht hk hd htd hkd empty front tail (reg.trans eq)
    (by rw [hf,index]) next
  exact h.mono (Nat.add_le_add_right (fieldFee_mono
    (by rw [reg]; exact vector_bound v hv) (by omega) (hv x)) _)

end GI.RAM.GraphControl
