module

public import GIReduce.LogSquared.Positions.TreePassiveOrdered

@[expose] public section

/-!
# Bound the squared dimension of all requests made for one ordered pair
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I X Y : Type} [Group S] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (ρ : RightAction S Y) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

open GI.Service
variable [DecidableEq S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (D : Service.Domain S X) (s : List S) (hs : listGroup s = ⊤)

variable [Fintype I] [DecidableEq I] (B : Finset I)

variable (h : Labels A ρ.toPerm f)
    {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

open GI.LogSquared.Coordinates Discrepancy
variable (u : I → ℕ) (hu : ∀ i, Nat.card (T i) ≤ 2^u i)
variable (x y : V) (t k : ℕ) (i : Batch.Index A B t k)
    (ht : Through A f) (w : I → ℕ) (hw : ∀ j, Periods (T j) (2^w j))
variable [fv : ∀ i, Fintype (A.V i)] [dv : ∀ i, DecidableEq (A.V i)]
    [fc : ∀ i, Fintype (A.covectors i)] [dc : ∀ i, DecidableEq (A.covectors i)]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)
variable (q : Success R (corrected A ρ.toPerm f h B R) x y)
variable (r₀ : source A ρ.toPerm f h B R x)
open Blocks.Operators
attribute [local instance] Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable [Finite V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]

variable (data : orderedData A ρ f D s hs B h R b u hu x y t k i ht field a q r₀)

def runRow := Blocks.Operators.program (sectionAt A ρ f D s hs B h R b u hu x field a)
  (supported ρ.toPerm f B) (rows A ρ.toPerm f h B R x t k) i (Discrepancy.outside f ρ.toPerm B)
  (outside_eq ρ.toPerm f B) (rowLift A ρ f h B R x y t k i q D) (rowLift_ok A ρ f h B R x y t k i q D) (ZMod p)
  (outsideSource R (corrected A ρ.toPerm f h B R) x) q.inside r₀
  (orderedInput A ρ f D s hs B h R b u hu x y t k i ht w hw field a q r₀ data)

variable (service : ∀ z, (orderedInput A ρ f D s hs B h R b u hu x y t k i ht w hw field a q r₀ data).Answer z)

theorem runRow_iff (g : rowLabels A ρ.toPerm f h B R x t k i) :
    (rowProjection A ρ.toPerm f h B R x t k i).rangeRestrict g ∈
      Transport.answers ((runRow A ρ f D s hs B h R b u hu x y t k i ht w hw field a q r₀ data).run service).answer ↔
    rowTest (sectionAt A ρ f D s hs B h R b u hu x field a) (supported ρ.toPerm f B)
      (rows A ρ.toPerm f h B R x t k) (outsideSource R (corrected A ρ.toPerm f h B R) x)
      q.inside (g.val*r₀) i := by
  rw [((runRow A ρ f D s hs B h R b u hu x y t k i ht w hw field a q r₀ data).run service).sound]
  exact pair_iff _ _ _ _ _ _ _ _ _ g

def rowDims := ((runRow A ρ f D s hs B h R b u hu x y t k i ht w hw field a q r₀ data).requests service).map
  (orderedInput A ρ f D s hs B h R b u hu x y t k i ht w hw field a q r₀ data).dim

theorem runRow_price :
    let ds := rowDims A ρ f D s hs B h R b u hu x y t k i ht w hw field a q r₀ data service
    FrameTree.Levels.squares ds ≤
      5*(e*n)^2*2^(∑ j ∈ B, 2*w j) ∧ ∀ d ∈ ds, d ≤ e*n := by
  apply program_price (sectionAt A ρ f D s hs B h R b u hu x field a)
    (supported ρ.toPerm f B) (rows A ρ.toPerm f h B R x t k) i (Discrepancy.outside f ρ.toPerm B)
    (outside_eq ρ.toPerm f B) (rowLift A ρ f h B R x y t k i q D) (rowLift_ok A ρ f h B R x y t k i q D) (ZMod p)
    (outsideSource R (corrected A ρ.toPerm f h B R) x) q.inside r₀
    (orderedInput A ρ f D s hs B h R b u hu x y t k i ht w hw field a q r₀ data) service
  · let _ := Module.Finite.of_basis field
    have hdim := (space A ρ f B h R x).finrank_le
    rw [← Module.finrank_mul_finrank (ZMod p) F (space A ρ f B h R x),
      finrank_eq_card_basis field,Fintype.card_fin]
    rw [finrank_eq_card_basis b,Fintype.card_fin] at hdim
    exact Nat.mul_le_mul_left _ hdim
  · rw [rowPeriod,Finset.mul_sum]


end Passive

end Mixed
end GI.LogSquared.Positions
end

