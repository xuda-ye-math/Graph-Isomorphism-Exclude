module

public import GIReduce.LogSquared.Positions.TreePassiveChildren

@[expose] public section

/-!
# Each ordered family request keeps precisely the complementary label domain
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
variable (x y : V) (t k : ℕ)
    (ht : Through A f) (w : I → ℕ) (hw : ∀ j, Periods (T j) (2^w j))
variable [fv : ∀ i, Fintype (A.V i)] [dv : ∀ i, DecidableEq (A.V i)]
    [fc : ∀ i, Fintype (A.covectors i)] [dc : ∀ i, DecidableEq (A.covectors i)]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)
variable (q : Success R (corrected A ρ.toPerm f h B R) x y)
open Blocks.Operators
attribute [local instance] Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable [Finite V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]

open Coupling
attribute [local instance] indexEq
variable (data : ∀ (i : Batch.Index A B t k) (g : source A ρ.toPerm f h B R x),
    orderedData A ρ f D s hs B h R b u hu x y t k i ht field a q g)
    (meet : ∀ j : Pair (source A ρ.toPerm f h B R x), j.Reply)

def familyChild (j : (rowFamily A ρ f D s hs B h R b u hu x y t k ht w hw field a q data meet).Job) :
    Cyclic (ZMod p) (Full (fun j : {j // j ∉ B} => T j.val) Y)
      ((rowFamily A ρ f D s hs B h R b u hu x y t k ht w hw field a q data meet).dim j)
      ((rowFamily A ρ f D s hs B h R b u hu x y t k ht w hw field a q data meet).Reply j) := by
  let z := j.1
  let P := orderedInput A ρ f D s hs B h R b u hu x y t k z.1 ht w hw field a q z.2 (data z.1 z.2)
  let E := rowImage A ρ.toPerm f h B R x t k z.1
  exact (inRow P j.2).along E.subtype E.subtype_injective

end Passive

end Mixed
end GI.LogSquared.Positions
end

