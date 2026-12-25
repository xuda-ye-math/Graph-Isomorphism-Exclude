module

public import GIReduce.LogSquared.Positions.TreeCutOrigin

@[expose] public section

/-!
# Presenting a prime affine leaf on the original faithful permutation domain
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open GI.LogSquared.Classical.Natural
variable {p : ℕ} [Fact p.Prime] {K G P V : Type} [Group K] [Group G]
    [Fintype P] [DecidableEq P] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (D : Domain K P) (j : G →* K) (hj : Function.Injective j)
    (E : Equation (ZMod p) G V)

structure Presentation (p : ℕ) [Fact p.Prime] (G V : Type) [Group G]
    [AddCommGroup V] [Module (ZMod p) V] where
  seeds : Passive.Seeds G
  rows : Coordinates (ZMod p) V

variable [DecidableEq K] (Z : Presentation p G V)

def frame : GI.Vector.Affine.Frame p P (Fintype.card P) where
  G := G
  eq := hj.decidableEq
  V := V
  finite := Module.finite_of_finite (ZMod p)
  π := (faithfulDomain j hj D).ρ
  faithful := (faithfulDomain j hj D).faithful
  points := D.points
  full := D.covers
  gens := Z.seeds.entries
  generated := Z.seeds.top
  action := E.linear
  coords := Z.rows
  bounded := GammaHat.of_surjective _ E.linear.left.rangeRestrict_surjective
    (GammaHat.of_injective _ (faithfulDomain j hj D).faithful (GammaHat.perm le_rfl))

def job : GI.Vector.Affine.Job (frame D j hj E Z) :=
  ⟨E.delta,E.law,E.target⟩

abbrev Present (p : ℕ) [Fact p.Prime] (K : Type) [Group K] :=
  ∀ {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W], ∀ i : H →* K, Function.Injective i →
    Equation (ZMod p) H W → Presentation p H W

variable {Q : Type} {R : Q → Type} {fee : Q → ℕ}

def affineBase (z : Present p K) (leaf : Simple (ZMod p) K R fee 1)
    (l : List (Probe K)) (sol : Group.IsSolvable (joint l)) :
    AffineBase (ZMod p) K R fee := by
  intro H W _ _ _ _ _ i hi T h
  exact leafPlan (job D i hi T (z i hi T)) i hi h leaf l sol

end Cut

end Mixed
end GI.LogSquared.Positions
end

