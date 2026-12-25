module

public import GIReduce.Algebra.Finite.Cost.Permutation.Schreier

@[expose] public section

/-!
# Sifting a candidate against tentative lower levels

On a missing image the current residue is returned immediately. The
successful lookup branch passes the filtered generator list and the
residue below the current point.
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {G X : Type*}

def sameImage (x : X) (r g : G) : Plan G X Bool :=
  (act x g).bind fun y => sends x y r

def lower [Fintype X] [One G] (x : X) (s : List G) (g : G) : Plan G X (Option (List G × G)) :=
  (orbit x s).bind fun R =>
  (representative x R g).bind fun r =>
  (sameImage x r g).bind fun b =>
  if b then (fixing x s).bind fun t => (remove g r).bind fun h => .done (some (t,h))
  else .done none

def missing [Fintype X] [One G] : List X → List G → G → Plan G X (Option G)
  | [], _, _ => .done none
  | x::xs, s, g => (lower x s g).bind fun r =>
    match r with
    | none => .done (some g)
    | some (t,h) => missing xs t h

def scan [Fintype X] [One G] (xs : List X) (s l : List G) : Plan G X (Option G) :=
  first (missing xs s) l

def lowerUnits (d a : ℕ) := orbitUnits d a + (repUnits d + (3+(a*2+2)))

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X) (x : X)

theorem sameImage_spec (r g : G) :
    Computes ρ (sameImage x r g) (decide (ρ.act x r = ρ.act x g)) 3 := by
  refine (Computes.act ρ _ _).bind (b := 2) ?_
  exact sends_spec ρ _ _ _

variable [Fintype X]

theorem lower_spec (s : List G) {a : ℕ} (ha : s.length ≤ a) (g : G) :
    let R := Sift.orbitReps ρ x s
    let r := Sift.representative ρ x R g
    Computes ρ (lower x s g)
      (if ρ.act x r = ρ.act x g then some (Sift.fixing ρ x s, Sift.residual ρ x R g)
       else none) (lowerUnits (Fintype.card X) a) := by
  dsimp only
  refine (orbit_spec ρ x s ha).bind ?_
  refine (representative_spec ρ x _ (Sift.orbitReps_length _ _ _) g).bind ?_
  refine (sameImage_spec ρ _ _ _).bind ?_
  simp only [decide_eq_true_eq]
  split
  · refine (fixing_spec ρ x s ha).bind ?_
    exact (remove_spec ρ _ _).thenRet (fun h => some (Sift.fixing ρ x s,h))
  · exact Computes.ret _ _ _

theorem missing_spec (xs : List X) (s : List G) {a : ℕ} (ha : s.length ≤ a) (g : G) :
    Computes ρ (missing xs s g) (Sift.missing ρ xs s g)
      (xs.length * lowerUnits (Fintype.card X) a) := by
  induction xs generalizing s g with
  | nil => exact Computes.ret _ _ _
  | cons x xs ih =>
    rw [missing,Sift.missing,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (lower_spec ρ x s ha g).bind ?_
    by_cases he : ρ.act x (Sift.representative ρ x (Sift.orbitReps ρ x s) g) = ρ.act x g <;>
      simp only [he, ↓reduceIte]
    · exact ih _ ((Sift.fixing_length ρ x s).trans ha) _
    · exact Computes.ret _ _ _

theorem scan_spec (xs : List X) (s l : List G) {a b k : ℕ}
    (ha : s.length ≤ a) (hb : xs.length ≤ b) (hk : l.length ≤ k) :
    Computes ρ (scan xs s l) (Sift.scan ρ xs s l)
      (k * (b * lowerUnits (Fintype.card X) a)) :=
  (first_spec (missing_spec ρ xs s ha) l).relax
    (Nat.mul_le_mul hk (Nat.mul_le_mul_right _ hb))

end GI.FiniteAlgebra.PermutationProgram
