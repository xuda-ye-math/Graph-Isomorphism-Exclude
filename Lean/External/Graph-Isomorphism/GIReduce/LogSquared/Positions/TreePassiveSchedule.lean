module

public import GIReduce.LogSquared.Positions.TreePassiveTails

@[expose] public section

/-!
# Freeze rows under the actual corrected subgroup and reuse each ordered pair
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
variable [fv : ∀ i, Fintype (A.V i)] [dv : ∀ i, DecidableEq (A.V i)]
    [fc : ∀ i, Fintype (A.covectors i)] [dc : ∀ i, DecidableEq (A.covectors i)]

attribute [local instance] indexEq

def rowSchedule : Batch.Schedule (rows A ρ.toPerm f h B R x t k) where
  rows := indexList A.catalogue B t k
  all := index_mem _ _ _ _
  gens := silentGens A ρ f D s hs B h R b u hu x
  reps := silentTails A ρ f D s hs B h R b u hu x y q
  covers := by rw [silentGens_eq]; exact (silentTails_spec A ρ f D s hs B h R b u hu x y q).2
  fixed := by
    rw [silentGens_eq]
    exact fun g hg j => kernel_fixes A ρ.toPerm f h B R x t k ht g hg j

theorem schedule_limits :
    let L := rowSchedule A ρ f D s hs B h R b u hu x y t k ht q
    L.asks.length ≤ (A.catalogue.rows t k).length ^ 2 ∧ L.reps.length ≤ cap B u := by
  intro L
  exact ⟨L.asks_count.trans (Nat.pow_le_pow_left (index_length A.catalogue B t k) 2),
    (silentTails_spec A ρ f D s hs B h R b u hu x y q).1⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

