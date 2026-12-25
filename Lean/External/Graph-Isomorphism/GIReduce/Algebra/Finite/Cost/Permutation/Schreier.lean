module

public import GIReduce.Algebra.Finite.Cost.Permutation.Orbit

@[expose] public section

/-!
# Accounting for transversal lookup and Schreier generators

The chosen image is evaluated once per lookup. The same orbit is shared
among all one-letter corrections at a level.
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {G X : Type*}

def sends (x y : X) (g : G) : Plan G X Bool :=
  (act x g).bind fun z => same z y

def fixing (x : X) (s : List G) : Plan G X (List G) := select (sends x x) s

def representative [One G] (x : X) (R : List G) (g : G) : Plan G X G :=
  (act x g).bind fun y => (same y x).bind fun e =>
  if e then .done 1 else (search (sends x y) R).bind fun r => .done (r.getD 1)

def remove (g r : G) : Plan G X G := (inv r).bind fun t => mul g t

def residual [One G] (x : X) (R : List G) (g : G) : Plan G X G :=
  (representative x R g).bind (remove g)

def step [One G] (x : X) (R : List G) (r a : G) : Plan G X G :=
  (mul r a).bind (residual x R)

def stabilizer [One G] [Fintype X] (x : X) (s : List G) : Plan G X (List G) :=
  (orbit x s).bind fun R => (letters s).bind fun t =>
  gather (fun r => collect (step x R r) t) R

def repUnits (d : ℕ) := 1+(1+d*2)
def residualUnits (d : ℕ) := repUnits d + 2
def stabUnits (d a : ℕ) := orbitUnits d a + (a + d*(2*a*(1+residualUnits d)))

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X) (x : X)

theorem sends_spec (y : X) (g : G) :
    Computes ρ (sends x y g) (decide (ρ.act x g = y)) 2 := by
  refine (Computes.act ρ _ _).bind (b := 1) ?_
  exact Computes.same ρ _ _

theorem fixing_spec (s : List G) {a : ℕ} (ha : s.length ≤ a) :
    Computes ρ (fixing x s) (Sift.fixing ρ x s) (a*2) :=
  (select_spec (sends_spec ρ x x) s).relax (Nat.mul_le_mul_right _ ha)

theorem representative_spec (R : List G) {d : ℕ} (hd : R.length ≤ d) (g : G) :
    Computes ρ (representative x R g) (Sift.representative ρ x R g) (repUnits d) := by
  unfold representative Sift.representative repUnits
  refine (Computes.act ρ _ _).bind ?_
  refine (Computes.same ρ _ _).bind ?_
  simp only [decide_eq_true_eq]
  split
  · exact Computes.ret _ _ _
  · exact ((search_spec (sends_spec ρ x _) R).thenRet (·.getD 1)).relax
      (Nat.mul_le_mul_right _ hd)

theorem remove_spec (g r : G) : Computes ρ (remove g r) (g*r⁻¹) 2 := by
  refine (Computes.inv ρ _).bind (b := 1) ?_
  exact Computes.mul ρ _ _

theorem residual_spec (R : List G) {d : ℕ} (hd : R.length ≤ d) (g : G) :
    Computes ρ (residual x R g) (Sift.residual ρ x R g) (residualUnits d) := by
  refine (representative_spec ρ x R hd g).bind ?_
  exact remove_spec ρ _ _

theorem step_spec (R : List G) {d : ℕ} (hd : R.length ≤ d) (r t : G) :
    Computes ρ (step x R r t) (Sift.residual ρ x R (r*t)) (1+residualUnits d) := by
  refine (Computes.mul ρ _ _).bind ?_
  exact residual_spec ρ x _ hd _

theorem stabilizer_spec [Fintype X] (s : List G) {a : ℕ} (ha : s.length ≤ a) :
    Computes ρ (stabilizer x s) (Sift.stabilizerList ρ x s) (stabUnits (Fintype.card X) a) := by
  have hd := Sift.orbitReps_length ρ x s
  refine (orbit_spec ρ x s ha).bind ?_
  refine ((letters_spec ρ s).relax ha).bind ?_
  refine (gather_spec (fun r => collect_spec (step_spec ρ x _ hd r) (Sift.letters s)) _).relax ?_
  rw [Sift.letters_length]
  exact Nat.mul_le_mul hd (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))

end GI.FiniteAlgebra.PermutationProgram
