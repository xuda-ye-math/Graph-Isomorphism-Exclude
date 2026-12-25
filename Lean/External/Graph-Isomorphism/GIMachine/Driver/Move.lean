module

public import GIMachine.Encoding.Unary

@[expose] public section

/-!
# Transfers with an explicit length counter

The first loop moves a whole word while recording its length.
The second moves exactly a given number of bits, leaving the next
frame and all older data untouched.
-/

namespace GI.RAM.Driver

def record (i j k : ℕ) : Program :=
  .loop (.nonempty i) (.seq (pushTop i j) (.seq (.op (.pop i)) (.op (.push k true))))

def consume (i j k : ℕ) : Program :=
  .loop (.nonempty k) (.seq (pushTop i j) (.seq (.op (.pop i)) (.op (.pop k))))

variable {i j k : ℕ} (s : State) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

include hij hik hjk

theorem record_exec (w : Bits) (h : s.reg i = w) :
    Executes (record i j k) s
      (((s.set i []).set j (w.reverse ++ s.reg j)).set k (ones w.length ++ s.reg k))
      (7*w.length+1) := by
  induction w generalizing s with
  | nil =>
    simp only [List.reverse_nil,List.length_nil,ones_zero,List.nil_append,s.set_eq h,State.set_id]
    exact .loop_stop (by simp [Test.eval,h])
  | cons b w ih =>
    let t := s.set j (b :: s.reg j)
    have hp : Executes (.op (.pop i)) t (t.set i w) 1 := by
      simpa [Op.apply,Op.cost,t,hij,h] using Executes.op t (.pop i)
    have hc : Executes (.op (.push k true)) (t.set i w)
        ((t.set i w).set k (true :: s.reg k)) 1 := by
      simpa [Op.apply,Op.cost,t,hik.symm,hjk.symm] using Executes.op (t.set i w) (.push k true)
    have he := Executes.loop_step (b := .nonempty i) (by simp [Test.eval,h])
      ((pushTop_exec h j).seq (hp.seq hc)) (ih _ (by simp [hik]))
    simp only [t,State.set_here,State.set_other _ hjk,
      State.swap_set _ hij.symm,State.swap_set _ hik.symm,State.swap_set _ hjk.symm,
      State.set_set,ones_append_true] at he
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 7*(w.length+1)+1 = 1+(1+2+(1+1+1))+(7*w.length+1) by omega]
    exact he

theorem consume_exec (w tail : Bits) (h : s.reg i = w ++ tail) (hc : s.reg k = ones w.length) :
    Executes (consume i j k) s
      (((s.set i tail).set j (w.reverse ++ s.reg j)).set k []) (7*w.length+1) := by
  induction w generalizing s with
  | nil =>
    simp only [List.nil_append] at h
    change s.reg k = [] at hc
    simp only [List.reverse_nil,List.nil_append,s.set_eq h,State.set_id,s.set_eq hc]
    exact .loop_stop (by simp [Test.eval,hc])
  | cons b w ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,ones_succ] at hc
    let t := s.set j (b :: s.reg j)
    have hp : Executes (.op (.pop i)) t (t.set i (w ++ tail)) 1 := by
      simpa [Op.apply,Op.cost,t,hij,h] using Executes.op t (.pop i)
    have hk : Executes (.op (.pop k)) (t.set i (w ++ tail))
        ((t.set i (w ++ tail)).set k (ones w.length)) 1 := by
      simpa [Op.apply,Op.cost,t,hik.symm,hjk.symm,hc] using Executes.op (t.set i (w ++ tail)) (.pop k)
    have he := Executes.loop_step (b := .nonempty k) (by simp [Test.eval,hc])
      ((pushTop_exec h j).seq (hp.seq hk)) (ih _ (by simp [hik]) (State.set_here ..))
    simp only [t,State.set_here,State.set_other _ hjk,
      State.swap_set _ hij.symm,State.swap_set _ hik.symm,State.swap_set _ hjk.symm,
      State.set_set] at he
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 7*(w.length+1)+1 = 1+(1+2+(1+1+1))+(7*w.length+1) by omega]
    exact he

end GI.RAM.Driver
