module

public import GIMachine.WindowInput.Tags

@[expose] public section

/-!
# Isolating a table without copying the tail

Each table is read in full before the search for inverse images. In
particular the cost of accessing one entry does not include the rest of
the packet or any unrelated values in the same input register.
-/

namespace GI.RAM.WindowInput

open Window

theorem nat_reverse (x : ℕ) : (Codec.nat.put x).reverse = false :: ones x := by
  change (ones x ++ [false]).reverse = _
  rw [List.reverse_append,ones_reverse]
  rfl

def field := Program.seq (readUnary 0 12) (.op (.push 12 false))

theorem field_run (x : ℕ) (w : Bits) (s : State) (h : s.reg 0 = Codec.nat.put x ++ w) :
    RunsTo field s ((s.set 0 w).set 12 ((Codec.nat.put x).reverse ++ s.reg 12)) (4*x+5) := by
  have he := (readUnary_exec s (show 0 ≠ 12 by decide) x w h).seq
    (Executes.op _ (.push 12 false))
  rw [Op.apply,Op.cost,State.set_here,State.set_set] at he
  rw [nat_reverse,List.cons_append]
  exact he.within.mono (by omega)

def sliceEntries := Program.loop (.nonempty 2) (.seq field (.op (.pop 2)))

theorem sliceEntries_run (xs : List ℕ) (n : ℕ) (hx : ∀ x ∈ xs, x < n)
    (w : Bits) (s : State) (h : s.reg 0 = labels xs ++ w) (hc : s.reg 2 = ones xs.length) :
    RunsTo sliceEntries s (((s.set 0 w).set 2 []).set 12
      ((labels xs).reverse ++ s.reg 12)) ((4*n+8)*xs.length+1) := by
  induction xs generalizing s with
  | nil =>
    change s.reg 0 = w at h
    change s.reg 2 = [] at hc
    simp only [show labels [] = [] from rfl, List.reverse_nil,List.nil_append,State.set_eq _ h,
      State.set_eq _ hc,State.set_id,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,hc])).within
  | cons x xs ih =>
    have ht : labels (x::xs) = Codec.nat.put (x+1) ++ labels xs := rfl
    rw [ht,List.append_assoc] at h
    rw [List.length_cons,ones_succ] at hc
    have hs := (field_run (x+1) _ s h).seq (Executes.op _ (.pop 2)).within
    simp (disch := decide) only [Op.apply,Op.cost,State.set_other,hc,List.tail_cons] at hs
    have he := RunsTo.loop_step (b := .nonempty 2) (by simp [Test.eval,hc]) hs
      (ih (fun a ha => hx a (List.mem_cons_of_mem _ ha)) _ (by simp) (by simp))
    simp (disch := decide) only [State.set_here,set_order,State.set_set] at he
    rw [ht,List.reverse_append,List.append_assoc,List.length_cons,Nat.mul_succ]
    exact he.mono (by have := hx x (List.mem_cons_self ..); omega)

def count := Program.seq (readUnary 0 7) (copy 7 2 4)

theorem count_run (n : ℕ) (w : Bits) (s : State) (h : s.reg 0 = Codec.nat.put n ++ w)
    (h₂ : s.reg 2 = []) (h₄ : s.reg 4 = []) (h₇ : s.reg 7 = []) :
    RunsTo count s (((s.set 0 w).set 2 (ones n)).set 7 (ones n)) (17*n+7) := by
  have hr := readUnary_exec s (show 0 ≠ 7 by decide) n w h
  rw [h₇,List.append_nil] at hr
  have he := hr.seq (copy_exec _ (show 7 ≠ 2 by decide) (show 7 ≠ 4 by decide)
    (by decide) (by simp [h₄]))
  simp (disch := decide) only [State.set_here, State.set_other, set_order,
    h₂,List.append_nil,ones_length] at he
  exact he.within.mono (by omega)

end GI.RAM.WindowInput
