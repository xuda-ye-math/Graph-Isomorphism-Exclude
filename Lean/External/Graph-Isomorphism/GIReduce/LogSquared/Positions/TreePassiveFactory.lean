module

public import GIReduce.LogSquared.Positions.TreePassiveResidualList

@[expose] public section

/-!
# Realize the adaptive row factory on the restricted complement image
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
variable (q : Success R (corrected A ρ.toPerm f h B R) x y)

open Blocks.Sections
variable {L Z K : Type} [Ring L] [AddCommGroup Z] [Module L Z] [Field K] [Algebra K L]
    [Module K Z] [IsScalarTower K L Z] [FiniteDimensional K Z]
    (U : Blocks.Sections.Cover L K (rowImage A ρ.toPerm f h B R x t k i) Z) (v z : Z)

structure RowSetup where
  grade : ∀ j : U.Ticket v z,
    Required (rowKernel A ρ.toPerm f h B R x t k i) (imageDomain A ρ f h B R x t k i)
      _ (rowResidual_eq A ρ f D s hs B h R b u hu x t k i ht) j.coset j.input (cap B u)
  meet : ∀ (j : U.Ticket v z) (a : Coupling.Pair (Tail.group j.coset)), a.Reply

include hw in
def rowFactory (data : RowSetup A ρ f D s hs B h R b u hu x t k i ht U v z) :
    U.Factory v z (rowPeriod B w) :=
  letI := Finite.of_injective _ D.faithful
  U.build v z (rowKernel A ρ.toPerm f h B R x t k i) (imageDomain A ρ f h B R x t k i)
    _ (rowResidual_eq A ρ f D s hs B h R b u hu x t k i ht) _ (imageListAt_top A ρ f h B R x y t k i q)
    (rowBounds A ρ f B h R u hu x t k i w hw) data.grade data.meet

end Passive

end Mixed
end GI.LogSquared.Positions
end

