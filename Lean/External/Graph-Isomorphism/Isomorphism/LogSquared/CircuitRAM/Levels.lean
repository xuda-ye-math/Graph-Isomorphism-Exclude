module

public import Isomorphism.LogSquared.CircuitRAM.Index

@[expose] public section

/-! # Level-indexed formulas for the two passes through a stabilizer chain -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM.First.Atom
namespace Wire

variable (v : View) (xs : List v.X) (s : List v.G)

def block (i : Fin xs.length) :=
  row v.D.ρ (xs.get i) (fixMany v.D.ρ (xs.take i.val) s)

def tests (i : Fin xs.length) :=
  let l := fixMany v.D.ρ (xs.take i.val) s
  let x := xs.get i
  (stabilizerList v.D.ρ x l).flatMap (walk v.D.ρ (xs.drop (i.val+1)) (fixing v.D.ρ x l))

theorem blocks_eq :
    (List.finRange xs.length).flatMap (block v xs s) = rows v.D.ρ xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change (List.finRange (xs.length+1)).flatMap _ = _
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,
      show (fun a : Fin xs.length => block v (x :: xs) s a.succ) = block v xs (fixing v.D.ρ x s) from rfl,ih]
    rfl

theorem tests_eq :
    (List.finRange xs.length).flatMap (tests v xs s) = trials v.D.ρ xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change (List.finRange (xs.length+1)).flatMap _ = _
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,
      show (fun a : Fin xs.length => tests v (x :: xs) s a.succ) = tests v xs (fixing v.D.ρ x s) from rfl,ih]
    rfl

def residue (g : v.G) (i : Fin (xs.length+1)) := Strip.part v s xs g i.val

theorem walk_eq (g : v.G) :
    (List.finRange (xs.length+1)).map (residue v xs s g) = walk v.D.ρ xs s g := by
  induction xs generalizing s g with
  | nil => rfl
  | cons x xs ih =>
    let d := residual v.D.ρ x (orbitReps v.D.ρ x s) g
    change (List.finRange (xs.length+1+1)).map _ = _
    rw [List.finRange_succ,List.map_cons,List.map_map,
      show residue v (x :: xs) s g ∘ Fin.succ = residue v xs (fixing v.D.ρ x s) d from rfl,ih]
    rfl

end Wire

end GI.LogSquared.StraightLine
end
