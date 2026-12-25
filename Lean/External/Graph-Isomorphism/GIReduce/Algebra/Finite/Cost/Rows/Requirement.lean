module

public import GIReduce.Algebra.Finite.Cost.Rows.Window
public import GIReduce.Algebra.Finite.Cost.Rows.Solve

@[expose] public section

/-!
# Evaluating the two homogenized lift equations

The left equation sends the upper endpoint into the chosen space.
The right equation makes its image agree with the original vector
modulo the cut, after scaling by the augmentation coordinate.
-/

namespace GI.FiniteAlgebra.RowProgram

open Module Dispatch

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    (a : Coordinates K V) (rs us : List V)

abbrev Sample (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  V × (V →ₗ[K] K)

def requirementsMap : K × End K V →ₗ[K] End K V × End K V :=
  Coordinates.homogeneous (requirements a rs us) (0,constraint a (rs ++ us) us 1)

def equation (z : Bool × Sample K V) (x : K × End K V) :=
  let y := requirementsMap a rs us x
  z.2.2 ((if z.1 then y.2 else y.1) z.2.1)

def requirement (z : Bool × Sample K V) (x : K × End K V) : Plan K V K :=
  (normalize (rs ++ us) z.2.1 a.tests).bind fun v =>
  .ask (.sub z.2.1 v) fun u =>
  .ask (.apply x.2 u.down) fun y =>
  .ask (.scale (if z.1 then x.1 else 0) u.down) fun b =>
  .ask (.sub y.down b.down) fun t =>
    observe a (if z.1 then us else rs) z.2.2 t.down

def requirementUnits (r u t : ℕ) :=
  (7*(r+u)+9)*t + observationUnits (r+u) t + 4

variable (z : Bool × Sample K V) (x : K × End K V)

theorem requirement_run :
    (requirement a rs us z x).run service = equation a rs us z x := by
  rw [requirement,Query.run_bind,normalize_run]
  let v := onto a (rs ++ us) z.2.1
  let y := x.2 v - (if z.1 then x.1 else 0) • v
  refine (observe_spec a (if z.1 then us else rs) z.2.2 y).1.trans ?_
  cases h : z.1
  · simp only [equation,y,h,Bool.false_eq_true,↓reduceIte,zero_smul,sub_zero]
    change _ = z.2.2 ((constraint a (rs ++ us) rs x.2 - x.1 • 0 : End K V) z.2.1)
    rw [smul_zero,sub_zero]
    rfl
  · simp only [equation,y,h,↓reduceIte]
    rw [map_sub (reduceRows us a.tests),map_smul (reduceRows us a.tests)]
    rfl

theorem requirement_units :
    units (requirement a rs us z x) ≤ requirementUnits rs.length us.length a.tests.length := by
  rw [requirement,units_bind,normalize_run,requirementUnits,add_assoc]
  let v := onto a (rs ++ us) z.2.1
  let y := x.2 v - (if z.1 then x.1 else 0) • v
  have h := (observe_spec a (if z.1 then us else rs) z.2.2 y).2
  have ht : (if z.1 then us else rs).length ≤ rs.length + us.length := by split <;> omega
  refine Nat.add_le_add ?_ (Nat.add_le_add_right (h.trans ?_) 4)
  · apply (normalize_units _ _ _).trans
    rw [List.length_append]
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _)) _

end GI.FiniteAlgebra.RowProgram
