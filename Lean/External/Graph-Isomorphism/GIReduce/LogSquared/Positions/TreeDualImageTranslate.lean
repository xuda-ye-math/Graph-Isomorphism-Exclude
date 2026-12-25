module

public import GIReduce.LogSquared.Positions.TreeDualImageGate
public import GIReduce.LogSquared.Positions.TreePassiveSweep

@[expose] public section

/-!
# Preserve all solutions over the actual outer cosets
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

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.LogSquared.Coordinates Module
variable {H F V C : Type} [Group H] [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (ctx : Context F H V C) {b : ℕ} (basis : Basis (Fin b) F C) (v w : V)
    {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq H] (domain : Domain H Y)
    {B : Type} {reply : B → Type} {fee : B → ℕ} {m : ℕ}
    (K : Subgroup H) (test : H → Bool) (ok : ∀ u, test u ↔ u ∈ K)
    (roots : List H) (ht : listGroup roots = ⊤) {cap : ℕ} (hc : K.index ≤ cap)

def translatedSet (u : H) :=
  mixedSet (onKernel ctx K).action C v ((ctx.move u 1).symm w)

include basis ok ht hc in
def translatePlan
    (branch : ∀ u, Cut.Plan reply fee (translatedSet ctx v w K u) m) :
    Cut.Plan reply fee (mixedSet ctx.action C v w) (K.index * m) := by
  let _ := Finite.of_injective _ domain.faithful
  have h := gate_lists test roots ht K ok hc
  exact Cut.widen
    (rightPlan _ K (translatedSet ctx v w K)
      (fun u g => (Batch.shifted ctx v w u 1 g.val).symm)
      (tails K test ok roots cap) h.1.covers domain
      (Stack.closed ctx.action basis ctx.commutes v w) branch)
    (Nat.mul_le_mul_right m h.2.le)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

