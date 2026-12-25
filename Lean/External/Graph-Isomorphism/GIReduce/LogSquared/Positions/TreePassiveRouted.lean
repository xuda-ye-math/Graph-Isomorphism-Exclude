module

public import GIReduce.LogSquared.Positions.TreePassiveRoute

@[expose] public section

/-!
# The ticket of each filtered request removes its actual parent batch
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

variable [Fintype I] [DecidableEq I]

variable (h : Labels A ρ.toPerm f)
    {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

open GI.LogSquared.Coordinates Discrepancy
variable (u : I → ℕ) (hu : ∀ i, Nat.card (T i) ≤ 2^u i)
variable (x y : V) (M t : ℕ)
    (ht : Through A f) (w : I → ℕ) (hw : ∀ j, Periods (T j) (2^w j))
variable [fv : ∀ i, Fintype (A.V i)] [dv : ∀ i, DecidableEq (A.V i)]
    [fc : ∀ i, Fintype (A.covectors i)] [dc : ∀ i, DecidableEq (A.covectors i)]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)
open Blocks.Operators
attribute [local instance] Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable [Finite V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]

open Coupling
attribute [local instance] indexEq
variable (data : ∀ (B : Finset I) (q : Success R (corrected A ρ.toPerm f h B R) x y)
    (i : Batch.Index A B t Test.familyCap) (g : source A ρ.toPerm f h B R x),
    orderedData A ρ f D s hs B h R b u hu x y t Test.familyCap i ht field a q g)
    (meet : ∀ (B : Finset I) (j : Pair (source A ρ.toPerm f h B R x)), j.Reply)
    (intersect : ∀ j : Pair S, j.Reply)

open FrameTree FrameTree.Levels
local notation "parent" => commonRun A ρ f D s hs h R b u hu x y M t ht w hw field a data meet intersect

theorem common_routed (g : ∀ j, (parent).Reply j) :
    ∃ l : List (Ticket A × List (parent).Job),
      (l.map Prod.fst).Sublist (FrameTree.pairs u A.catalogue Finset.univ M t Test.familyCap) ∧
      l.flatMap Prod.snd = (parent).plan.requests g ∧
      ∀ q ∈ l, squares (q.2.map (parent).dim) ≤ ticketPrice A w (e*n) q.1 ∧
        ∀ j ∈ q.2, (parent).dim j ≤ e*n ∧ j.1 = q.1.1 := by
  rw [pairs_eq]
  refine route (fun B => batchRun A ρ f D s hs B h R b u hu x y t Test.familyCap ht w hw field a (data B) (meet B)) g
    (fun B => Batch.eligible A.catalogue B t Test.familyCap) (e*n)
    (ticketPrice A w (e*n)) Prod.fst ?_
    (fun B => batchRun_trace A ρ f D s hs B h R b u hu x y t Test.familyCap ht w hw field a (data B) (meet B))
    (tests A ρ f D s hs h R b u hu x y field a M t intersect) _ (tests_trace A ρ f D s hs h R b u hu x y field a M t intersect)
  intro B q hq
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

