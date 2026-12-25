module

public import GIReduce.LogSquared.Positions.TreePassiveRoundInherit

@[expose] public section

/-!
# Keep the old small-section cutoff on every new central extension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p k b : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (q : v.q.H →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [Fintype I] [DecidableEq I] (ι : I → Index P) (hi : Injective ι)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    (h : ∀ i, (D i).KernelBound k)

variable (hs : Small b v.q.H)

omit [Fintype (minima Q)] [Fintype I] [DecidableEq I] [∀ i, DecidableEq (simpleType P (ι i))] in
include hq hs in
theorem axis_threshold (i : Index P) :
    Nat.card (simpleType P i) ≤ 2^b := by
  have hQ := hs.section_of (IsSection.of_surjective q hq)
  have ht := IsSection.of_surjective (MonoidHom.id (simpleType P i)) surjective_id
  exact hQ _ (ht.along_injective (component P i) (component_injective P i))

omit [Fintype (minima Q)] [Fintype I] [DecidableEq I] [∀ i, DecidableEq (simpleType P (ι i))] in
include hq hs in
theorem paired_small (i : I) : Small b (D i).position :=
  (D i).small (Small.of_order (axis_threshold v q hq P hs (ι i)))

omit [Fintype (minima Q)] [Fintype I] [DecidableEq I] [∀ i, DecidableEq (simpleType P (ι i))] in
include hq hs h in
theorem paired_cap (i : I) :
    Nat.clog 2 (Nat.card (D i).position) ≤ pairRate k*b :=
  ((D i).orderBits (h i)).trans (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow
    (axis_threshold v q hq P hs (ι i))))

end Passive

end Mixed
end GI.LogSquared.Positions
end

