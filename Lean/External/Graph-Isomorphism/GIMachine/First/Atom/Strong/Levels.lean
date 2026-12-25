module

public import GIMachine.First.Atom.View
public import GITheory.Group.Sift.Transport

@[expose] public section

/-!
# Indexed descriptions of a chain repair

A missing residual is found by stripping through each shorter prefix.
A repair examines the Schreier generators at that level and tests
them only against the remaining points. Both descriptions preserve
the recursive algorithm's first-witness order.
-/

noncomputable section

namespace GI.RAM.First.Atom.Strong

open GI.Sift

variable (v : View)

def failure (s : List v.G) (x : v.X) (g : v.G) : Option v.G :=
  let R := orbitReps v.D.ρ x s
  if v.D.ρ.act x (representative v.D.ρ x R g) = v.D.ρ.act x g then none else some g

def attempt (s : List v.G) (xs : List v.X) (g : v.G) (i : Fin xs.length) : Option v.G :=
  failure v (fixMany v.D.ρ (xs.take i.val) s) (xs.get i)
    (strip v.D.ρ (xs.take i.val) s g)

def test (s : List v.G) (xs : List v.X) (i : Fin xs.length) : Option v.G :=
  let l := fixMany v.D.ρ (xs.take i.val) s
  let x := xs.get i
  scan v.D.ρ (xs.drop (i.val+1)) (fixing v.D.ρ x l) (stabilizerList v.D.ρ x l)

theorem missing_eq (s : List v.G) (xs : List v.X) (g : v.G) :
    (List.finRange xs.length).findSome? (attempt v s xs g) = missing v.D.ρ xs s g := by
  induction xs generalizing s g with
  | nil => rfl
  | cons x xs ih =>
    have hs : attempt v s (x :: xs) g ∘ Fin.succ =
        attempt v (fixing v.D.ρ x s) xs (residual v.D.ρ x (orbitReps v.D.ρ x s) g) := by
      funext i
      rfl
    change (List.finRange (xs.length+1)).findSome? (attempt v s (x :: xs) g) = _
    rw [List.finRange_succ, List.findSome?_cons, List.findSome?_map, hs, ih]
    rw [show attempt v s (x :: xs) g 0 = failure v s x g from rfl, failure, missing]
    split_ifs <;> rfl

theorem repair_eq (s : List v.G) (xs : List v.X) :
    (List.finRange xs.length).findSome? (test v s xs) = repair v.D.ρ xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have hs : test v s (x :: xs) ∘ Fin.succ = test v (fixing v.D.ρ x s) xs := by
      funext i
      rfl
    change (List.finRange (xs.length+1)).findSome? (test v s (x :: xs)) = _
    rw [List.finRange_succ, List.findSome?_cons, List.findSome?_map, hs, ih]
    rfl

end GI.RAM.First.Atom.Strong
