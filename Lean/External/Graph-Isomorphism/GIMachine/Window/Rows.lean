module

public import GIMachine.Window.Entry

@[expose] public section

/-!
# A counted row of unary labels

The input carries a terminating constructor rather than a length.
Counting while prefixing the decoded entries restores both their
original order and the header of the local permutation codec.
-/

namespace GI.RAM.Window

def chunks {α : Type*} (k : ℕ) (f : α → Bits) : List α → Bits
  | [] => [false]
  | x::xs => true :: false :: (f x ++ (ones k ++ chunks k f xs))

def tagged {α : Type*} (k : ℕ) (f : α → Bits) (xs : List α) := ones k ++ chunks k f xs

theorem tagged_nil {α : Type*} (k : ℕ) (f : α → Bits) :
    tagged k f [] = Codec.nat.put k := rfl

theorem tagged_cons {α : Type*} (k : ℕ) (f : α → Bits) (x : α) (xs : List α) :
    tagged k f (x::xs) = Codec.nat.put (k+1) ++ (f x ++ tagged k f xs) := by
  rw [wire_unary,ones_add,List.append_assoc]
  rfl

def row (xs : List ℕ) := tagged 10 numeral xs.reverse

def labels (xs : List ℕ) := xs.flatMap (fun x => Codec.nat.put (x+1))

theorem labels_append (xs ys : List ℕ) : labels (xs ++ ys) = labels xs ++ labels ys :=
  List.flatMap_append

def rowLoop := Program.loop (.top 0) readEntry

theorem row_loop (xs : List ℕ) (n : ℕ) (hx : ∀ k ∈ xs, k < n)
    (w : Bits) (s : State) (h : s.reg 0 = chunks 10 numeral xs ++ w)
    (hd : clearDigits s) :
    RunsTo rowLoop s (((s.set 0 (false::w)).set 5 (ones xs.length ++ s.reg 5)).set 6
      (labels xs.reverse ++ s.reg 6)) (81*(n+1)^2 * xs.length+1) := by
  induction xs generalizing s with
  | nil =>
    change s.reg 0 = false :: w at h
    simp only [List.length_nil,List.reverse_nil,ones_zero,List.nil_append,Nat.mul_zero,Nat.zero_add,
      State.set_eq _ h,State.set_id,show labels [] = [] from rfl]
    exact (Executes.loop_stop (by simp [Test.eval,h])).within
  | cons k xs ih =>
    rw [chunks,List.cons_append,List.cons_append,List.append_assoc,List.append_assoc] at h
    have hk := hx k (List.mem_cons_self ..)
    have hi : ∀ x ∈ xs, x < n := fun x hx' => hx x (List.mem_cons_of_mem _ hx')
    have he := RunsTo.loop_step (b := .top 0) (by simp [Test.eval,h])
      (readEntry_run s k _ h hd) (ih hi _ (by simp) hd)
    simp (disch := decide) only [set_order,State.set_set,State.set_here,State.set_other] at he
    rw [List.length_cons,ones_add,List.append_assoc,List.reverse_cons,labels_append,
      List.append_assoc (labels xs.reverse),Nat.mul_succ]
    have ha : (k+1)^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_of_lt_of_le hk
      (Nat.le_succ n))) 2
    rw [show labels [k] = Codec.nat.put (k+1) by simp [labels]]
    refine he.mono ?_
    have : 0 < (n+1)^2 := by positivity
    omega

def readRow := Program.seq (.seq (dropPrefix 10) rowLoop)
  (.seq dropBit (prependUnary 5 6))

def clearRow (s : State) := clearDigits s ∧ s.reg 5 = []

theorem readRow_run (xs : List ℕ) (n : ℕ) (hl : xs.length = n)
    (hx : ∀ k ∈ xs, k < n) (w : Bits) (s : State) (h : s.reg 0 = row xs ++ w)
    (hd : clearRow s) :
    RunsTo readRow s ((s.set 0 w).set 6 (Codec.nat.put n ++ (labels xs ++ s.reg 6)))
      (120*(n+1)^3) := by
  rw [row,tagged,List.append_assoc] at h
  have h₁ := (dropPrefix_run 10 _ _ h).within.seq (row_loop xs.reverse n
    (fun k hk => hx _ (List.mem_reverse.mp hk)) w _ (State.set_here ..) hd.1)
  simp (disch := decide) only [State.set_set,State.set_other,List.length_reverse,
    List.reverse_reverse,hl,hd.2,List.append_nil] at h₁
  obtain ⟨x,hx',hc⟩ := h₁
  have he := hx'.seq ((dropBit_run false w _ (by simp)).seq
    (prependUnary_exec _ (show 5 ≠ 6 by decide) n (by simp)))
  simp (disch := decide) only [set_order,State.set_set,State.set_here] at he
  rw [State.set_eq _ (show (s.set 0 w).reg 5 = [] from hd.2)] at he
  refine he.within.mono ?_
  ring_nf at hc ⊢
  omega

end GI.RAM.Window
