module

public import GIMachine.Window.Rows
public import GIMachine.Encoding.Skip
public import GIModel.Vector

@[expose] public section

/-!
# Decoding a zero-based label vector

The entry routine for permutations restores a positive label. Removing
its leading one yields an ordinary unary natural, including zero. The
counter still records the number of entries and supplies the vector
length. The caller may preserve unrelated data in all higher registers.
-/

namespace GI.RAM.First.Least

open Window

def readField := Program.seq readEntry (.op (.pop 6))

theorem readField_run (s : State) (n : ℕ) (w : Bits)
    (h : s.reg 0 = true :: false :: (numeral n ++ (ones 10 ++ w))) (hd : clearDigits s) :
    RunsTo readField s (((s.set 0 w).set 5 (true :: s.reg 5)).set 6
      (Codec.nat.put n ++ s.reg 6)) (82*(n+1)^2) := by
  have he := (readEntry_run s n w h hd).seq (Executes.op _ (.pop 6)).within
  simp only [Op.cost,Op.apply,State.set_here,State.set_set,wire_unary,ones_succ,
    List.cons_append,List.tail_cons] at he
  rw [wire_unary]
  exact he.mono (by have : 0 < (n+1)^2 := by positivity
                    omega)

def scan := Program.loop (.top 0) readField

theorem scan_run (xs : List ℕ) (n : ℕ) (hx : ∀ k ∈ xs, k < n)
    (w : Bits) (s : State) (h : s.reg 0 = chunks 10 numeral xs ++ w)
    (hd : clearDigits s) :
    RunsTo scan s (((s.set 0 (false::w)).set 5 (ones xs.length ++ s.reg 5)).set 6
      (RAM.fields xs.reverse ++ s.reg 6)) (83*(n+1)^2*xs.length+1) := by
  induction xs generalizing s with
  | nil =>
    change s.reg 0 = false :: w at h
    simp only [List.length_nil,List.reverse_nil,ones_zero,List.nil_append,Nat.mul_zero,Nat.zero_add,
      State.set_eq _ h,State.set_id,fields_nil]
    exact (Executes.loop_stop (by simp [Test.eval,h])).within
  | cons k xs ih =>
    rw [chunks,List.cons_append,List.cons_append,List.append_assoc,List.append_assoc] at h
    have hk := hx k List.mem_cons_self
    have hi : ∀ x ∈ xs, x < n := fun x hx' => hx x (List.mem_cons_of_mem _ hx')
    have he := RunsTo.loop_step (b := .top 0) (by simp [Test.eval,h])
      (readField_run s k _ h hd) (ih hi _ (by simp) hd)
    simp (disch := decide) only [set_order,State.set_set,State.set_here,State.set_other] at he
    have ha : (k+1)^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have hf : RAM.fields (xs.reverse ++ [k]) = RAM.fields xs.reverse ++ Codec.nat.put k := by
      simp [RAM.fields,List.flatMap_append]
    rw [List.length_cons,ones_add,List.append_assoc,List.reverse_cons,hf,
      List.append_assoc (RAM.fields xs.reverse),Nat.mul_succ]
    refine he.mono ?_
    have : 0 < (n+1)^2 := by positivity
    omega

def readVector := Program.seq (.seq (dropPrefix 10) scan) (.seq dropBit (prependUnary 5 6))

theorem readVector_run {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < n)
    (s : State) (h : s.reg 0 = row (List.ofFn f)) (hd : clearRow s) (hc : s.reg 6 = []) :
    RunsTo readVector s ((s.set 0 []).set 6 ((Codec.nat.vector n).put f))
      (125*(n+1)^3) := by
  let xs := List.ofFn f
  have hx : ∀ k ∈ xs.reverse, k < n := by
    intro k hk
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hk)
    exact hf i
  have h₁ := (dropPrefix_run 10 _ _ h).within.seq (scan_run xs.reverse n hx [] _
    (by rw [State.set_here,List.append_nil]) hd.1)
  simp (disch := decide) only [State.set_set,State.set_other,List.length_reverse,
    List.reverse_reverse,hd.2,hc,List.append_nil] at h₁
  obtain ⟨t,ht,hu⟩ := h₁
  have he := ht.seq ((dropBit_run false [] _ (by simp)).seq
    (prependUnary_exec _ (show 5 ≠ 6 by decide) xs.length (by simp)))
  simp (disch := decide) only [set_order,State.set_set,State.set_here] at he
  rw [State.set_eq _ (show (s.set 0 []).reg 5 = [] from hd.2)] at he
  refine he.within.mono ?_
  have hl : xs.length = n := List.length_ofFn
  rw [hl] at hu ⊢
  ring_nf at hu ⊢
  omega

end GI.RAM.First.Least
