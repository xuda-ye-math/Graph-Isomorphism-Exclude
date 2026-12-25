module

public import GIReduce.LogSquared.Positions.TreePassiveSocle

@[expose] public section

/-!
# Socle size, individual permutation degrees and their sum after the residual comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {Q : Type} [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]

variable [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

include hq main h hw in
theorem socle_bounds :
    (4*t+1) * Fintype.card (Index P) ≤
      Named.countRate * (Nat.clog 2 r * A.dimensions) ∧
    (4*t+1) * (∑ i, Upper.weight P i) ≤ Named.orderRate * A.squareCost ∧
    (∑ i, Movement.axisBits (simpleType P) i) ≤ LayerCharge.rate * ∑ i, A.width i ∧
    ∀ j, Movement.axisBits (simpleType P) j ≤ r := by
  have hb := Upper.bound P A hq (projected A t q h) main
  let L := layer q P
  let B := A.onGroup L.subtype
  let _ : ∀ i, Finite (B.E i) := fun i => inferInstanceAs (Finite (A.E i))
  have _ : Group.IsSolvable B.kernel := kernel_solvable B t (strict_restrict A t h L)
  have hp := axes_onto q hq P
  refine ⟨hb.1.trans (Nat.mul_le_mul_left _ (A.linear_width hw)),hb.2,
    (B.index_charge (axes q P) hp main).2,fun j => ?_⟩
  obtain ⟨i,hi⟩ := B.axis_width (axes q P) hp j
  exact hi.trans (hw i)

omit [Fintype (minima Q)] in
include hq h hw in
theorem power_degree [Finite Q] [Group.IsSolvable q.ker] (hr : RadicalFree Q) (M : minima Q) :
    Nat.card (P M).index ≤ r^2 :=
  Upper.degree A hq hr (Nat.succ_pos _) (projected A t q h) hw M (P M)

end Passive

end Mixed
end GI.LogSquared.Positions
end

