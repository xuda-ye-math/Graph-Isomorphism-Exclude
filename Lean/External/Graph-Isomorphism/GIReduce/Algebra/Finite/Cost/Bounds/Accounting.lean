module

public import GIReduce.Algebra.Finite.Cost.Bounds.Terminal

@[expose] public section

/-!
# A uniform rate for the counted row programs

The phase allowance pays for dimension, inspection or family scans.
The second allowance covers the row reductions used either in a
terminal case or at a split. The two rates use the same data limits
throughout the main and auxiliary recursions.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

open Module RowProgram
open scoped IsMulCommutative

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {h : ℕ} {N : Frame.{u,v} p P} {c : Capacity P}

def affineLimit (b g : ℕ) := algebraLimit b g + (solveLimit b + solveLimit b)

def affineFee (e : Fits c N h) (x : Affine N) (hs : N.action.Scalar) :
    Fee (affineLimit c.b c.g) :=
  let _ := N.coords.decEq
  let _ := (data N).decEq
  let ds := NormalList.derived N.π N.points N.gens 1
  if ds.all (fun g => decide (x.f g = 0)) then
    plus (algebraFee e) <|
      match N.gens.find? (fun g => decide (N.action.character g ≠ 1)) with
      | none => free _
      | some g =>
        let v := x.f g
        let w := (N.action.act g - 1) x.target + x.f g
        if v = 0 then free _ else
          let z := ((data N).solve N.coords (N.action.evaluate v) w).getD 0
          plus (evaluationFee e v w) (if z = 0 then free _ else inverseFee e z)
  else free _

def bodyLimit (c : Capacity P) :=
  splitLimit c.b + (affineLimit c.b c.g + subspaceLimit c.b c.g)

def localLimit (p : ℕ) (c : Capacity P) := phaseLimit p c + bodyLimit c

def forAffine (e : Fits c N h) (x : Affine N) (hs : N.action.Scalar) : Fee (bodyLimit c) :=
  plus (free _) (plus (affineFee e x hs) (free _))

def forRows (e : Fits c N h) (x : Rows N) (a : SmallRows c x) (hs : N.action.Scalar) :
    Fee (bodyLimit c) :=
  plus (free _) (plus (free _) (subspaceFee e x a hs))

def forCut (c : Capacity P) (f : Fee (interiorLimit c.b)) (g : Fee (joinLimit c.b)) :
    Fee (bodyLimit c) :=
  plus (plus f g) (free _)

end GI.FiniteAlgebra.Dispatch.Cost
