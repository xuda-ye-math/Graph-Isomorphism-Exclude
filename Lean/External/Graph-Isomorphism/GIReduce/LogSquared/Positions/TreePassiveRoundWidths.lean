module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCap

@[expose] public section

/-!
# Individual and total widths on the retained coordinates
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

variable [Fintype Y] (main : CFSG) (gap : Gap (named v.P.L v.q.incl) ⊤ z.t)

def Panel.widthSum (A : Panel z) := ∑ i, finrank (A.L.E i) (A.L.V i) *
    Nat.clog 2 (Nat.card (A.L.E i))

def widthRate := 32 * LayerCharge.rate

omit [Fact p.Prime] [Fintype Y] [Fintype (minima Q)] [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (simpleType P (ι i))] in
include D in
theorem paired_index (i : I) :
    w i ≤ 32 * Movement.axisBits (simpleType P) (ι i) := by
  have H := log_budget (Finite.one_lt_card (α := (D i).model.field))
    ((D i).model.sizes.vectors (Simple.embeds_minIndex _))
  rwa [(D i).model.cost] at H

omit [DecidableEq I] [∀ i, DecidableEq (simpleType P (ι i))] in
include q hq P ι hi D main gap in
theorem retained_width :
    (∀ i, w i ≤ 32*z.r) ∧ (∑ i, w i) ≤ widthRate * v.P.widthSum := by
  classical
  let _ : Finite v.q.H := Finite.of_injective _ v.q.injective
  let A := named v.P.L v.q.incl
  let _ : ∀ i, Finite (A.E i) := fun i => v.P.fields i
  have H := (socle_bounds A z.t q hq P main gap v.P.width).2.2
  refine ⟨fun i => (paired_index P ι D i).trans (Nat.mul_le_mul_left 32 (H.2 _)),?_⟩
  have he : (∑ i, w i) ≤ ∑ j, 32*Movement.axisBits (simpleType P) j :=
    Finset.sum_le_sum_of_injOn ι hi.injOn (Finset.subset_univ _)
      (fun i _ => paired_index P ι D i) (fun _ _ _ => Nat.zero_le _)
  rw [← Finset.mul_sum] at he
  rw [widthRate,mul_assoc]
  exact he.trans (Nat.mul_le_mul_left 32 H.1)

end Passive

end Mixed
end GI.LogSquared.Positions
end

