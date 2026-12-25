module

public import GIReduce.LogSquared.Positions.BlockMotionInstall
public import GIReduce.LogSquared.Positions.TreePassiveRoundOrderInputs

@[expose] public section

/-!
# The actual tail membership test and quotient bound supply ordered coordinates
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

open Sections

def ordered : orderedCoords A ρ f D s hs B h R b u hu x y t k i ht field a q r₀ := by
  let _ := Finite.of_injective _ D.faithful
  have hw' : ∀ j, Periods (T j) (2^u j) :=
    fun j g => ⟨Nat.card (T j),Nat.card_pos,hu j,pow_card_eq_one'⟩
  have bounds := rowBounds A ρ f B h R u hu x t k i u hw'
  intro j
  let P := (row_presentation A ρ f D s hs B h R b u hu x y t k i field a q j).some
  exact Motion.install j.input P _ _ _ _ (Tail.top j.coset
    (imageDomain A ρ f h B R x t k i).member_iff)
    (by rw [Subgroup.index_eq_card]; exact (bounds _).1)

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

