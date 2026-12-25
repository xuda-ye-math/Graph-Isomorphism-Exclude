module

public import GIReduce.LogSquared.Positions.TreeCutCornerLayer

@[expose] public section

/-!
# Only the triangular description of the label section remains as a block input
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
variable {J : Type} [DecidableEq J] (b : J → RingFrame F)
variable (s : ∀ i, Pivot (b i)) (i : J)
variable (Y : Type) [AddCommGroup Y] [Module (frameRing b) Y]
variable {G : Type} [Group G]

structure RowRule (G : Type) [Group G] where
  A : Strip (b i).E G (pinSpace b s i Y) (b i).W
  u : G → ((b i).R →ₗ[(b i).E] pinSpace b s i Y)
  a : G → (End (b i).E (b i).R)ˣ
  d : G → ((b i).W →ₗ[(b i).E] (b i).R)

def rowFormula (r : RowRule b s i Y G) (x : parts b s i Y) (g : G) :=
  rawMove r.A r.u r.a r.d x g

def ruleForm (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [Finite Y]
    (r : RowRule b s i Y G) : BlockForm p G := by
  classical
  letI : Algebra (ZMod p) (b i).E := Algebra.compHom (b i).E (algebraMap (ZMod p) F)
  letI : FiniteDimensional (ZMod p) (b i).E := Module.Finite.of_finite
  letI : FiniteDimensional (b i).E (pinSpace b s i Y) := Module.Finite.of_finite
  exact {
    F := (b i).E
    e := finrank (ZMod p) (b i).E
    basis := Module.finBasis _ _
    V := pinSpace b s i Y
    R := (b i).R
    W := (b i).W
    A := r.A
    u := r.u
    a := r.a
    d := r.d }

end Cut

end Mixed
end GI.LogSquared.Positions
end

