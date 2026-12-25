module

public import GIMachine.First.Wreath.Greedy.Frame

@[expose] public section

/-!
# One matching iteration on the wire

A positive state carries the next row and the current permutation.
A failure state persists. Each successful move swaps the two slots
before applying the old permutation.
-/

namespace GI.RAM.First.Blocks.Greedy

open GI.Tables GI.Faithful Formula

variable {q : ℕ}

def active (i : ℕ) (π : Perm q) :=
  true :: (Codec.nat.put i ++ (Codec.permutation q).put π)

def state (i : ℕ) : Option (Perm q) → Bits
  | none => [false]
  | some π => active i π

def index (w : Bits) := field w.tail 0

def current (w : Bits) := afterFields w.tail 1

def position (w : Bits) (i : ℕ) := field (current w) (i+1) - 1

def candidate (s q : ℕ) (matrix w : Bits) (j : ℕ) :=
  present (Restrict.cell s q matrix (index w) (position w j))

def updated (q : ℕ) (w : Bits) (j : ℕ) :=
  true :: (Codec.nat.put (index w+1) ++
    Meet.writeRow q (fun k => position w (swap (index w) j k) + 1))

def advance (s q : ℕ) (matrix w : Bits) :=
  if w.headD false then
    let j := choose q (index w) (candidate s q matrix w)
    if j = q then [false] else updated q w j
  else [false]

theorem index_active (i : ℕ) (π : Perm q) : index (active i π) = i := field_zero _ _

theorem current_active (i : ℕ) (π : Perm q) :
    current (active i π) = (Codec.permutation q).put π := Restrict.after_one _ _

theorem position_active (i : ℕ) (π : Perm q) (j : Fin q) :
    position (active i π) j.val = (π j).val := by
  have e := Meet.value_at π j []
  rw [List.append_nil] at e
  rw [position,current_active,e,Nat.add_sub_cancel]

theorem updated_active (i j : Fin q) (π : Perm q) :
    updated q (active i.val π) j.val = active (i.val+1) (π * Equiv.swap i j) := by
  rw [updated,index_active]
  conv_rhs => unfold active
  apply congrArg (List.cons true)
  apply congrArg (List.append _)
  apply Meet.writeRow_eq
  intro k
  rw [swap_eq,position_active,Equiv.Perm.mul_apply]

theorem candidate_active (v : Instance) (i : Fin v.arity) (π : Perm v.arity)
    (j : Fin v.arity) :
    candidate v.degree v.arity v.matrix (active i.val π) j.val = 1 ↔ v.edge i (π j) := by
  rw [candidate,index_active,position_active,v.cell,Instance.edge]
  cases v.input.cells i (π j) with
  | none => exact iff_of_false (by change 0 ≠ 1; decide) (by simp)
  | some _ => exact iff_of_true rfl rfl

theorem advance_active (v : Instance) (i : Fin v.arity) (π : Perm v.arity) :
    advance v.degree v.arity v.matrix (active i.val π) =
      state (i.val+1) (step v.edge i π) := by
  rw [advance,ite_eq_left (by rfl),index_active,step]
  dsimp only
  cases h : ((List.finRange v.arity).drop i.val).find? (fun j => v.edge i (π j)) with
  | none => rw [choose_none (candidate_active v i π) h,ite_eq_left rfl]; rfl
  | some j =>
    rw [choose_some (candidate_active v i π) h,ite_eq_right j.isLt.ne,updated_active]
    rfl

theorem advance_limit (v : Instance) (i : ℕ) (h : v.arity ≤ i) (π : Perm v.arity) :
    advance v.degree v.arity v.matrix (active i π) = [false] := by
  rw [advance,ite_eq_left (by rfl),index_active]
  dsimp only
  rw [choose_miss (by intro k lo hi; omega),ite_eq_left rfl]

def trace (v : Instance) (i : ℕ) := state i (rounds v.edge i)

theorem advance_eq (v : Instance) (i : ℕ) :
    advance v.degree v.arity v.matrix (trace v i) = trace v (i+1) := by
  rw [trace,trace,rounds]
  split
  · rename_i hi
    cases rounds v.edge i with
    | none => rfl
    | some π => exact advance_active v ⟨i,hi⟩ π
  · rename_i hi
    cases rounds v.edge i with
    | none => rfl
    | some π => exact advance_limit v i (by omega) π

end GI.RAM.First.Blocks.Greedy
