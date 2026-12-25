module

public import GIReduce.LogSquared.Positions.BlockMotionProjected
public import GIReduce.LogSquared.Positions.TreePassiveOrdered

@[expose] public section

/-!
# Inner ambiguity at every actual ordered row ticket
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

open Passive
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
local notation "U₀" => actionAt A ρ f D s hs B h R b u hu x y t k i field a q

omit [IsScalarTower (ZMod p) F V] in
theorem row : Law (U₀).twist (rowKernel A ρ.toPerm f h B R x t k i) :=
  of_projection (sectionAt A ρ f D s hs B h R b u hu x field a)
    (supported ρ.toPerm f B) (Passive.rows A ρ.toPerm f h B R x t k) i (Discrepancy.outside f ρ.toPerm B)
    (outside_eq ρ.toPerm f B) (rowLift A ρ f h B R x y t k i q D)
    (rowLift_ok A ρ f h B R x y t k i q D) (ZMod p) (corrected A ρ.toPerm f h B R)
    (Passive.commutes A ρ.toPerm f h B R) (sectionAt_kernel A ρ f D s hs B h R b u hu x field a)

theorem row_ticket {v z : space A ρ f B h R x} (j : (U₀).Ticket v z) :
    Law j.input.action.twist
      ((rowKernel A ρ.toPerm f h B R x t k i).subgroupOf (Sections.Tail.group j.coset)) :=
  Law.ticket (U := U₀) (row A ρ f D s hs B h R b u hu x y t k i field a q) j

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

