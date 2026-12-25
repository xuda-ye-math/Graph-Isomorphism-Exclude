module

public import GIReduce.LogSquared.Positions.TreeDualImageAxisPlan

@[expose] public section

/-!
# Restore the actual scalar and shorten the resulting vector transporter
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

include hs hv in
def restoreAxis (a : Stack.Reply (N.projectiveSet v w)) :
    Stack.Reply {g | N.action.act g v = w} := by
  let r := N.restoreLine hs hv a.answer a.sound
  let L := N.domain
  exact ⟨BudgetTest.shorten L.member r.answer,
    (BudgetTest.shorten_exact _ L.member_iff _).trans r.exact,
    BudgetTest.shorten_limit _ L.member_iff _⟩

include hs hv hw lay hj in
def vectorImage :
    Cut.Plan R fee {g | N.action.act g v = w} (finrank (ZMod p) N.V) :=
  Cut.finish (axisPlan N hs v w hv hw f δ lay D j hj send) (restoreAxis N hs v w hv)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

