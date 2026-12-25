module

public import GIReduce.LogSquared.Positions.TreeCutSupplied

@[expose] public section

/-!
# Ordinary projective comparison with an installed affine descent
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

variable {F G V : Type} [Field F] [Finite F] [CharP F p] [Algebra (ZMod p) F]
    [FiniteDimensional (ZMod p) F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (z : Present p K) (prime : Scalar f (ZMod p) R fee 1)

def preparedAffine : Affine F K R fee (finrank (ZMod p) F) := by
  intro H W _ _ _ _ _ i hi A
  letI : Module (ZMod p) W := Module.compHom W (algebraMap (ZMod p) F)
  letI : IsScalarTower (ZMod p) F W := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI := FiniteDimensional.trans (ZMod p) F W
  exact listedAffine f D l hl hp prime i hi A (z i hi (toBase A (ZMod p)))

def preparedOrdinary (s : Splitter F)
    (scalar : Scalar f F R fee (finrank (ZMod p) F)) (j : G →* K) (hj : Function.Injective j)
    (U : Blocks.Sections.Cover F F G V) (X Y : Submodule F V) :
    Plan R fee (labels U X Y) (charge (finrank (ZMod p) F) X) :=
  primary U f hp j hj s scalar (preparedAffine f D l hl hp z prime) X Y

end Cut

end Mixed
end GI.LogSquared.Positions
end

