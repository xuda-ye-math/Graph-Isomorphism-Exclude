module

public import GIReduce.LogSquared.Positions.TreePassiveResidualList

@[expose] public section

/-!
# Bound the transversal within the common span stabilizer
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
variable (x y : V) (t k : ℕ) (ht : Through A f)
variable (q : Success R (corrected A ρ.toPerm f h B R) x y)

open Blocks.Sections

abbrev silentGroup := (corrected A ρ.toPerm f h B R).subgroupOf (source A ρ.toPerm f h B R x)

include D hs b hu in
theorem silent_index : (silentGroup A ρ f B h R x).index ≤ cap B u := by
  let _ := Finite.of_injective _ D.faithful
  have ho := output A ρ f D s hs B h R b u hu
  have hi : corrected A ρ.toPerm f h B R ≤ source A ρ.toPerm f h B R x :=
    Batch.included R _ x
  have hb : (corrected A ρ.toPerm f h B R).index ≤ cap B u :=
    (RightCosets.count _ ho.1.distinct ho.1.covers).symm.le.trans ho.2.1
  exact (Nat.le_mul_of_pos_right _ (source A ρ.toPerm f h B R x).index_pos).trans
    ((Subgroup.relIndex_mul_index hi).le.trans hb)

def silentGens := liftList (source A ρ.toPerm f h B R x)
  (gens A ρ f D s hs B h R b u)
  ((output A ρ f D s hs B h R b u hu).1.generated.le.trans (Batch.included R _ x))

theorem silentGens_eq : listGroup (silentGens A ρ f D s hs B h R b u hu x) = silentGroup A ρ f B h R x := by
  rw [silentGens,liftList_eq,(output A ρ f D s hs B h R b u hu).1.generated]

def silentTails := tails (silentGroup A ρ f B h R x) _
  (memberAt_iff _ D _ (output A ρ f D s hs B h R b u hu).1.generated
    (source A ρ.toPerm f h B R x)) q.gens (cap B u)

theorem silentTails_spec :
    (silentTails A ρ f D s hs B h R b u hu x y q).length ≤ cap B u ∧
      Covers (silentGroup A ρ f B h R x) (silentTails A ρ f D s hs B h R b u hu x y q) := by
  let _ := Finite.of_injective _ D.faithful
  exact tails_spec _ _ _ _ _ q.top (silent_index A ρ f D s hs B h R b u hu x)

end Passive

end Mixed
end GI.LogSquared.Positions
end

