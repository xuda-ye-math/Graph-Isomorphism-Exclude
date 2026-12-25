module

public import GIReduce.LogSquared.Positions.TreeCutAffineRec
public import GIReduce.Algebra.Finite.ScalarRestriction

@[expose] public section

/-!
# Restriction of a cocycle to prime coordinates pays exactly the field degree
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (E : Equation F G V) {B : Submodule F V} (hb : E.linear.Stable B)
open GI.LogSquared.Classical.Natural

variable {Q : Type} {R : Q → Type} {fee : Q → ℕ} {K : Type} [Group K]

variable (k : Type) [Field k] [Algebra k F] [FiniteDimensional k F]

def toBase [Module k V] [IsScalarTower k F V] : Equation k G V where
  linear := GI.FiniteAlgebra.Transport.restrict k E.linear
  delta := E.delta
  law := E.law
  target := E.target

def extendAffine (s : Splitter k) (leaf : AffineBase k K R fee) :
    Affine F K R fee (finrank k F) := by
  intro H W _ _ _ _ _ j hj D
  letI : Module k W := Module.compHom W (algebraMap k F)
  letI : IsScalarTower k F W := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI := FiniteDimensional.trans k F W
  let t := affinePrime s leaf j hj (toBase D k)
  exact widen t (by rw [one_mul,finrank_mul_finrank])

variable {L : Type} [Group L] (f : K →* L)
    {p : ℕ} [Fact p.Prime] [Finite F] [CharP F p] [Algebra (ZMod p) F]
    [FiniteDimensional (ZMod p) F] [Finite G] [FiniteDimensional F V]

def primaryOrdinary (U : Blocks.Sections.Cover F F G V)
    (hp : IsPGroup p f.ker) (ι : G →* K) (hi : Function.Injective ι)
    (s : Splitter F) (spl : Splitter (ZMod p))
    (scalar : Scalar f F R fee (finrank (ZMod p) F)) (leaf : AffineBase (ZMod p) K R fee)
    (X Y : Submodule F V) :
    Plan R fee (labels U X Y) (charge (finrank (ZMod p) F) X) :=
  primary U f hp ι hi s scalar (extendAffine (ZMod p) spl leaf) X Y

end Cut

end Mixed
end GI.LogSquared.Positions
end

