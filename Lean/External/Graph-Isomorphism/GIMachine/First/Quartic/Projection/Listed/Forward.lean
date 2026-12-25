module

public import GIMachine.First.Quartic.Projection.Listed.Safe
public import GIMachine.First.Quartic.Projection.Listed.Wire

@[expose] public section

/-!
# The boundary of a singleton comparison

A true tag asks for a comparison and saves the pending stack. A false
tag returns the next internal state. This interface also permits an
external program for a singleton that needs a larger machine.
-/

namespace GI.RAM.QuarticProjection.Listed.Model

variable (M : Model)

def request : M.State → Option (Fin M.q × M.Pair)
  | (.test (_+1) I p,_) =>
    if h : I.card = 1 then some (Tables.Subset.Domain.single I h,M.compact p) else none
  | _ => none

def Valid (P : M.Accept) (x : M.State) :=
  ∀ i p, M.request x = some (i,p) → P i p

def forward (L : M.Leaf) (x : M.State) : Bits :=
  match M.request x with
  | none => false :: M.encode (M.move L x)
  | some (i,p) => true :: (Driver.frame (M.stack x.2) ++ (Codec.nat.put i.val ++ M.coset p))

theorem move_request (L : M.Leaf) (x : M.State) (i : Fin M.q) (p : M.Pair)
    (h : M.request x = some (i,p)) :
    M.move L x = (.value (M.shorten (L i p)),x.2) := by
  obtain ⟨t,s⟩ := x
  cases t with
  | value | scan => contradiction
  | test n I v =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [request] at h
      split at h
      · rename_i e
        cases h
        rw [move,start,ite_eq_right (by omega : I.card ≠ 0),dite_eq_left e]
      · contradiction

theorem valid_test (P : M.Accept) (L : M.Leaf) {n : ℕ} {I : M.SetOfSlots}
    {p : M.Pair} (s : M.Stack) (h : M.Safe L P n I p) :
    M.Valid P (.test n I p,s) := by
  intro i b he
  cases n with
  | zero => contradiction
  | succ n =>
    rw [request] at he
    split at he
    · rename_i e
      cases he
      rwa [Safe,ite_eq_right (by omega : I.card ≠ 0),dite_eq_left e] at h
    · contradiction

end GI.RAM.QuarticProjection.Listed.Model
