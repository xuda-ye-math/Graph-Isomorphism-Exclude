module

public import GIReduce.LogSquared.Positions.TreeCutProduct

@[expose] public section

/-!
# Ordinary and affine descent over a product with primary kernel and solvable tail
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {K I S : Type} [Group K] [Group S] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : K →* ((∀ i, T i) × S))

variable {p : ℕ} [Fact p.Prime] [Finite K] [DecidableEq K] [Group.IsSolvable S]
    {P : Type} [Fintype P] [DecidableEq P] (D : Domain K P)
    (l : List I) (hl : ∀ i, i ∈ l) (hp : IsPGroup p f.ker)
    {Q : Type} {R : Q → Type} {fee : Q → ℕ}

def listedBase (z : Present p K) (scalar : Scalar f (ZMod p) R fee 1) :
    AffineBase (ZMod p) K R fee := by
  have nil := hp.isNilpotent
  have base : Simple (ZMod p) K R fee 1 := by
    intro H W _ _ _ _ _ j hj U hs
    exact scalar j hj U hs (simple_scalar U f hp j hj hs)
  intro H W _ _ _ _ _ i hi A h
  exact affineBase D z base (l.map (factorProbe f)) (joint_solvable f l hl inferInstance) i hi A h

variable {F G V : Type} [Field F] [Finite F] [CharP F p] [Algebra (ZMod p) F]
    [FiniteDimensional (ZMod p) F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]

def listedOrdinary (z : Present p K)
    (s : Splitter F) (spl : Splitter (ZMod p))
    (scalar : Scalar f F R fee (finrank (ZMod p) F))
    (prime : Scalar f (ZMod p) R fee 1)
    (j : G →* K) (hj : Function.Injective j)
    (U : Blocks.Sections.Cover F F G V) (X Y : Submodule F V) :
    Plan R fee (labels U X Y) (charge (finrank (ZMod p) F) X) :=
  primaryOrdinary f U hp j hj s spl scalar (listedBase f D l hl hp z prime) X Y

end Cut

end Mixed
end GI.LogSquared.Positions
end

