module

public import GIReduce.LogSquared.Positions.TreeDualImageAxis

@[expose] public section

/-!
# One line call over the commutant fits the original prime dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.Vector.Affine
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] (N : GI.Vector.Affine.Frame.{0,0} p P d)
    (hs : N.action.Simple) (v w : N.V) (hv : v ≠ 0) (hw : w ≠ 0)
local notation "𝔼" => GI.FiniteAlgebra.LinearRight.commutant (GI.Vector.Affine.Frame.action N) (GI.Vector.Affine.Frame.opBasis N)
local notation "field₀" => IsField.toField (GI.Vector.Affine.Frame.endomorphism_field N hs (nontrivial_of_ne v 0 hv))
variable [DecidableEq P] {K L B : Type} [Group K] [Group L] [Group B]
    [Finite K] [DecidableEq K] (f : K →* L) (δ : K →* B) {M : ℕ}
    (lay : ImageLayer f δ p M) (D : Domain K P) (j : N.G →* K) (hj : Function.Injective j)
    {Q : Type} {R : Q → Type} {fee : Q → ℕ} (send : Packets p f R fee)

include hs hv hw lay hj in
def axisPlan : Cut.Plan R fee (N.projectiveSet v w) (finrank (ZMod p) N.V) := by
  classical
  let _ : Field 𝔼 := field₀
  let _ : FiniteDimensional (ZMod p) N.V := Module.Finite.of_finite
  let _ : FiniteDimensional 𝔼 N.V := Module.Finite.of_finite
  have hf : Finite 𝔼 := Module.finite_of_finite (ZMod p)
  have hi := axis_scalar N hs v hv (f.comp j) (δ.comp j) (lay.restrict j hj)
  let T := Cut.genuine (lineAction N hs v hv)
  let z := Cut.sendSpaces D j hj (Cut.shortSeeds N.G) T (Module.finBasis 𝔼 N.V) hi
    (send 𝔼) (rowSpan 𝔼 [v]) (rowSpan 𝔼 [w])
  refine Cut.widen (Cut.rename z (axis_set N hs v w hv hw)) ?_
  rw [Cut.charge,Cut.axis_span,finrank_span_singleton hv,one_mul,
    Module.finrank_mul_finrank]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

