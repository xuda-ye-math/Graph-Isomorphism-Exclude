module

public import GIMachine.Quartic.Solvable.Stack.Machine
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# A bounded encoding of the two-call machine

The mode bit precedes a length-delimited input or reply. Each
suspended parent contributes one length-delimited input; the
indices of its two children are proof data and use no register.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Stack.Machine

open Labels

variable {J : Type 1} (D : Spec J)

def saved : List (Pending D) → Bits
  | [] => []
  | p :: l => pair (D.input p.parent) (saved l)

def budget (r limit : ℕ) := (2*limit+1)*(r+1)+1

variable {D}

def data (m : Machine D) : Bits :=
  if m.active then D.input m.current else D.output m.current

def word (m : Machine D) : Bits :=
  m.active :: pair m.data (saved D m.stack)

theorem saved_nil (l : List (Pending D)) : saved D l = [] ↔ l = [] := by
  cases l with
  | nil => simp [saved]
  | cons p l =>
    have n : saved D (p :: l) ≠ [] := by
      intro e
      have f := congrArg List.length e
      rw [saved,pair_length,List.length_nil] at f
      omega
    simp [n]

theorem saved_length {limit : ℕ} {target b : Bits} {l : List (Pending D)}
    (h : linked D limit target l b) :
    (saved D l).length ≤ (2*limit+1)*reserve D l := by
  induction l generalizing b with
  | nil => simp [saved]
  | cons p l ih =>
    obtain ⟨_,hp,h⟩ := h
    rw [saved,pair_length,reserve,Nat.mul_add]
    apply Nat.add_le_add _ (ih h)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ((D.smallIn p.parent).trans hp)) 1).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem word_length {m : Machine D} {limit r : ℕ} {target : Bits}
    (h : m.Valid limit target) (hc : m.cost ≤ r) :
    m.word.length ≤ budget r limit := by
  have hd : m.data.length ≤ limit := by
    unfold data
    split
    · exact (D.smallIn _).trans h.1
    · exact (D.smallOut _).trans h.1
  have hs : reserve D m.stack ≤ r := (Nat.le_add_left _ _).trans hc
  rw [word,List.length_cons,pair_length,budget,Nat.mul_succ,Nat.add_comm (_ * r)]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)
    ((saved_length h.2).trans (Nat.mul_le_mul_left _ hs))) _

theorem run_length (D : Spec J) (x : J) (n : ℕ) :
    (run D x n).word.length ≤ budget (D.rank x) (D.room x) :=
  word_length (valid_run D x n) ((run_cost D x n).trans (Nat.sub_le _ _))

end GI.RAM.First.Quartic.Inflation.Solvable.Stack.Machine

