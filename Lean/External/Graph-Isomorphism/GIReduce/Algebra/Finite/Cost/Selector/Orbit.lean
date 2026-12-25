module

public import GIReduce.Algebra.Finite.Cost.Selector.Partition
public import GIReduce.Algebra.Finite.Cost.Permutation.Monotone

@[expose] public section

/-!
# Computing a label orbit and testing transitivity
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Partition

open PermutationProgram

variable {G X : Type*} [Fintype X]

def reached [One G] (x : X) (s : List G) : Plan G X (List X) :=
  (orbit x s).bind (collect (act x))

def transitive [One G] (x : X) (s : List G) (xs : List X) : Plan G X (List X × Bool) :=
  (reached x s).bind fun t =>
  (every (fun y => any (same y) t) xs).bind fun b => .done (t,b)

def reachUnits (b g : ℕ) := orbitUnits b g + b
def transitiveUnits (b g : ℕ) := reachUnits b g + b*b

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)
    (x : X) (s : List G) {b g : ℕ} (hd : Fintype.card X ≤ b) (hg : s.length ≤ g)

def points := (Sift.orbitReps ρ x s).map (ρ.act x)

include hd in
omit [DecidableEq G] in
theorem points_length : (points ρ x s).length ≤ b :=
  (List.length_map ..).le.trans ((Sift.orbitReps_length ρ x s).trans hd)

include hd hg

theorem reached_spec : Computes ρ (reached x s) (points ρ x s) (reachUnits b g) := by
  refine ((orbit_spec ρ x s hg).relax (orbitUnits_mono hd le_rfl)).bind ?_
  refine (collect_spec (Computes.act ρ x) _).relax ?_
  rw [Nat.mul_one]
  exact (Sift.orbitReps_length ρ x s).trans hd

theorem transitive_spec (xs : List X) (hb : xs.length ≤ b) :
    let t := points ρ x s
    Computes ρ (transitive x s xs) (t, xs.all fun y => decide (y ∈ t))
      (transitiveUnits b g) := by
  intro t
  refine (reached_spec ρ x s hd hg).bind ?_
  have he (y : X) : Computes ρ (any (same y) t) (decide (y ∈ t)) b := by
    refine ((any_spec t (fun z _ => Computes.same ρ y z)).relax ?_).replace ?_
    · rw [Nat.mul_one]
      exact points_length ρ x s hd
    · rw [Bool.eq_iff_iff]
      simp
  exact ((every_spec xs (fun y _ => he y)).thenRet (t,·)).relax (Nat.mul_le_mul_right _ hb)

end GI.FiniteAlgebra.Dispatch.Cost.Partition
