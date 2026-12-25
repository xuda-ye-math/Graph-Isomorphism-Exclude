module

public import GIReduce.LogSquared.Coordinates.PhysicalCell
public import GIReduce.LogSquared.Coordinates.Numbered

@[expose] public section

/-! # Unnumbered local replies and the physical source label -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Affine
open GI.Vector.Affine.Frame
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d b m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    (A : GI.Vector.Coordinates.Family (N.actionOver F))

namespace GenuineRow

abbrev Solver (b : ℕ) :=
  ∀ (a : A.I) (v w : A.W a), Dispatch.Result (Genuine.solutions (A.fixed a) v w) 0 b

variable (S : Solver A b)

def localCalls : MatchTable.Local (N := N) A b :=
  fun x i => MatchTable.numbered A x i (S _ _ _)

def fixed (x : N.VectorPair) (a : A.I) :=
  (S a (A.q a (N.powerOver F x.source)) (A.q a (N.powerOver F x.target))).answer

def moved (x : N.VectorPair) (a : A.I) (g : N.G) :=
  Dispatch.Result.shift (A.labels.stabilizer a).subtype g
    (fixed A S (Coordinate.Chart.back x g) a)

private theorem twice (i : Fin (Fintype.card A.I)) (g : N.G)
    (r : Option (GeneratorCoset (A.labels.stabilizer (A.numbering i)))) :
    Dispatch.Result.shift (A.numbered.labels.stabilizer i).subtype g
      (Dispatch.Result.shift (A.stabilizer A.numbering i).symm.toMonoidHom 1 r) =
    Dispatch.Result.shift (A.labels.stabilizer (A.numbering i)).subtype g r := by
  cases r with
  | none => rfl
  | some z =>
    simp only [Dispatch.Result.shift,Option.map_some,List.map_map,mul_one]
    rfl

theorem cancel (x : N.VectorPair) (i : Fin (Fintype.card A.I)) (g : N.G) :
    shifted A x (localCalls A S) i g = moved A S x (A.numbering i) g :=
  twice A i g (fixed A S (Coordinate.Chart.back x g) (A.numbering i))

end GenuineRow

end GI.LogSquared.Coordinates.Native
end
