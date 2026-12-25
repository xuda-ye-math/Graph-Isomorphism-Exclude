module

public import GIReduce.Algebra.Finite.Cost.Preimage.Limits

@[expose] public section

/-!
# Charges on the actual affine and subspace terminal branches

A failed dimension check or an empty carrying space skips the
multiplicative preimage. In the affine branch a nonzero derived
displacement skips the character scan and starts full translation.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Fibers

open scoped IsMulCommutative

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {h : ℕ}

def vector (e : Fits c N h) (v w : N.V) (hs : N.action.Scalar) :
    Fee (powerLimit p (Fintype.card P) c.b c.g) :=
  let _ := N.coords.decEq
  let _ := (data N).decEq
  if v = 0 then free _ else
    let z := ((data N).solve N.coords (N.action.evaluate v) w).getD 0
    if hz : z = 0 then free _ else
      power e hs (N.action.makeUnit (data N) z hz) 1
        (Nat.one_lt_two_pow (by unfold ScalarProgram.operatorBits; omega))

def affine (e : Fits c N h) (x : Affine N) (hs : N.action.Scalar) :
    Fee (limit p (Fintype.card P) c.b c.g) :=
  let _ := N.coords.decEq
  let _ := (data N).decEq
  let ds := NormalList.derived N.π N.points N.gens 1
  plus (detection e x) <|
    if ds.all (fun g => decide (x.f g = 0)) then
      plus (plus (choose e hs) <|
        match N.gens.find? (fun g => decide (N.action.character g ≠ 1)) with
        | none => plus (additive e x) (free _)
        | some g => plus (free _) (vector e (x.f g) ((N.action.act g - 1) x.target + x.f g) hs))
        (free _)
    else plus (free _) (full e x)

def subspace (e : Fits c N h) (x : Rows N) (hs : N.action.Scalar) :
    Fee (limit p (Fintype.card P) c.b c.g) :=
  let _ := (data N).decEq
  if (echelon x.rs N.coords.tests).length = (echelon x.ts N.coords.tests).length then
    match N.action.pickUnit (data N) (N.action.carryRows N.coords (data N) x.rs x.ts) with
    | none => free _
    | some z =>
      let f := power e hs z (N.action.powerIndex N.coords (data N) x.rs p)
        ((ScalarProgram.powerIndex_lt N.action N.coords (data N) x.rs).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ
            (Nat.mul_le_mul_left _ (data_bounds e).2))))
      plus (free _) (plus (plus (free _) (plus (free _) f)) (free _))
  else free _

end GI.FiniteAlgebra.Dispatch.Cost.Fibers
