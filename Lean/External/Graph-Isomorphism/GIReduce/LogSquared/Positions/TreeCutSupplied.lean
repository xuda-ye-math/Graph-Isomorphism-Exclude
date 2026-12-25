module

public import GIReduce.LogSquared.Positions.TreeCutFrameRun

@[expose] public section

/-!
# Affine service from one input presentation and the scalar endpoints of a listed product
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

variable (prime : Scalar f (ZMod p) R fee 1)
    {F V G : Type} [Field F] [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F]
    [Group G] [Finite G] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def listedAffine (j : G →* K) (hj : Function.Injective j)
    (E : Equation F G V) (Z : letI : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) F)
      Presentation p G V) :
    Plan R fee (fibre E) (finrank (ZMod p) F * finrank F V) := by
  letI : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) F)
  letI : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI := FiniteDimensional.trans (ZMod p) F V
  let x := job D j hj (toBase E (ZMod p)) Z
  have nil := hp.isNilpotent
  have leaf : Simple (ZMod p) K R fee 1 := by
    intro H W _ _ _ _ _ i hi U hs
    exact prime i hi U hs (simple_scalar U f hp i hi hs)
  let r := frameRun x j hj leaf (l.map (factorProbe f)) (joint_solvable f l hl inferInstance)
  exact widen r (finrank_mul_finrank (ZMod p) F V).symm.le

def fromCoordinates (j : G →* K) (hj : Function.Injective j)
    (E : Equation F G V) (s : Passive.Seeds G)
    (b : Coordinates (ZMod p) F) (a : Coordinates F V) :
    Plan R fee (fibre E) (finrank (ZMod p) F * finrank F V) := by
  letI : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) F)
  letI : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact listedAffine f D l hl hp prime j hj E ⟨s,expanded b a⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

