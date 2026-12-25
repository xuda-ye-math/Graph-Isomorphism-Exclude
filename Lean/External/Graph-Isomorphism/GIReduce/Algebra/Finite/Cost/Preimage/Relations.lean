module

public import GIReduce.Algebra.Finite.Cost.Preimage.Lift
public import GIReduce.Algebra.Finite.Cost.Preimage.Image

@[expose] public section

/-!
# Source relations and the representative

The diagonal correction for each input generator makes one scalar
lift. One more lift gives the target representative, and one source
power supplies the relation killing the cyclic image order.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Transport

variable {G H : Type*} [Group G] [Group H] [DecidableEq H]

def corrections (s t : ℕ) (a : G × H) : List (G × H) → Plan G H (List G)
  | [] => .done []
  | z :: zs =>
    (corrections s t a zs).bind fun rs =>
    (lift s t a z.2).bind fun v =>
    (sourceInv v).bind fun w =>
    (sourceMul z.1 w).bind fun x => .done (x::rs)

variable {s t : ℕ} (hG : ∀ g : G, g^s.factorial = 1) (ht : t ∣ s.factorial)
    (a : G × H) (ps : List (G × H)) (y : H)
include hG ht

theorem corrections_spec :
    Computes (corrections s t a ps)
      (ps.map fun z => z.1 * (scalarLift s t a z.2)⁻¹) (ps.length * (liftUnits s + (1+1))) := by
  induction ps with
  | nil => exact (Computes.done _).relax (Nat.zero_le _)
  | cons z zs ih =>
    rw [corrections,List.map_cons,List.length_cons,Nat.succ_mul]
    refine ih.bind ?_
    refine (lift_spec hG ht _ _).bind ?_
    refine (Computes.sourceInv _).bind ?_
    exact (Computes.source _ _).bind (b := 0) (Computes.done _)

def success (s t : ℕ) (a : G × H) (ps : List (G × H)) (y : H) : Plan G H (List G × G) :=
  (spow a.1 t).bind fun v =>
  (corrections s t a ps).bind fun rs =>
  (lift s t a y).bind fun w => .done (v::rs,w)

def successUnits (s g : ℕ) := powUnits s + (g * (liftUnits s + (1+1)) + liftUnits s)

theorem success_spec :
    Computes (success s t a ps y)
      (relations ps a.1 t (scalarLift s t a),scalarLift s t a y)
      (successUnits s ps.length) := by
  unfold success successUnits
  refine (source_power _ (divisor (Nat.le_of_dvd (Nat.factorial_pos _) ht))).bind ?_
  refine (corrections_spec hG ht _ _).bind ?_
  exact (lift_spec hG ht _ _).bind (b := 0) (Computes.done _)

end GI.FiniteAlgebra.ScalarProgram
