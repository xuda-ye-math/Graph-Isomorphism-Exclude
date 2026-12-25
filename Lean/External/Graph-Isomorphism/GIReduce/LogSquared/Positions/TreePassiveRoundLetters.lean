module

public import GIReduce.LogSquared.Positions.TreePassiveRoundRetain
public import GITheory.LogSquared.Positions.MoveFive

@[expose] public section

/-!
# Charge every disjoint five-letter block on the discarded alternating axes
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

include hq main h hw in
theorem counted_letters (m : omitSet → ℕ)
    (e : ∀ i : omitSet, alternatingGroup (Fin (m i)) ≃* simpleType P i.val) :
    t * (∑ i, m i / 5) ≤ Named.countRate * (Nat.clog 2 r * ∑ i, A.width i) := by
  let B := A.onGroup (layer q P).subtype
  let _ : ∀ i, Finite (B.E i) := fun i => inferInstanceAs (Finite (A.E i))
  have hp := selectedAxes_onto q hq P (fun i : omitSet => i.val) Subtype.val_injective
  have hg := projected B t (omitted q P omitSet) (strict_restrict A t h (layer q P))
  let u : (∀ i, alternatingGroup (Fin (m i))) →* ∀ i : omitSet, simpleType P i.val :=
    MonoidHom.pi fun i => (e i).toMonoidHom.comp (Pi.evalMonoidHom _ i)
  have hu : Injective u := by
    intro x y he
    exact funext fun i => (e i).injective (congrFun he i)
  refine (Nat.mul_le_mul_right _ (show t ≤ 4*t+1 by omega)).trans
    ((B.gap_letters main hp hg m u hu).trans (Nat.mul_le_mul_left _ ?_))
  exact (A.linear_width hw).trans (Nat.mul_le_mul_left _
    (Finset.sum_le_sum fun i _ => Upper.dim_le A i))

end Passive

end Mixed
end GI.LogSquared.Positions
end

