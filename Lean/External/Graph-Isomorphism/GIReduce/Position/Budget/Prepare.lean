module

public import GIReduce.Position.Batches.PrimeCorrection
public import GIReduce.Position.Budget.Span
public import GIReduce.Position.Batches.Align
public import GIReduce.Position.Batches.Derived

@[expose] public section

/-!
# Preparing a single aligned call from a generator coset

Use the given representative for one coefficient-unit calculation.
Attach subgroup membership proofs to the listed generators. The length
of the resulting list is exactly the length of the input list.
-/

noncomputable section

namespace GI.Position.Batches.Context

open Module GI.FiniteAlgebra.Transport BudgetTest

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) (M : Subgroup H) (U W : Submodule F V) (z : H)

open GI.FiniteAlgebra

variable (c : GeneratorCoset M) (hc : c.solutions = D.alignSet M U W z)

def eligibleGens : List (D.batchGroup M U) :=
  (internal (c.generators.map M.subtype)).map
    (Subgroup.inclusion (D.span_generates M U W z c hc).le)

theorem eligibleGens_length :
    (D.eligibleGens M U W z c hc).length = c.generators.length := by
  simp only [eligibleGens,internal,List.length_map,List.length_attach]

theorem eligibleGens_top :
    listGroup (D.eligibleGens M U W z c hc) = ⊤ := by
  rw [eligibleGens,listGroup_map,internal_generated,Subgroup.map_top_of_surjective]
  exact fun g => ⟨⟨_,(D.span_generates M U W z c hc).ge g.property⟩,rfl⟩

variable [DecidableEq F] {p k m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
    (rs ts : List V) (hr : rowSpan F rs = U) (ht : rowSpan F ts = W)

def alignUnit := (D.primeCorrection e a b rs ts (c.rep.val*z)).getD 1

include hc hr ht in
theorem alignUnit_correct :
    U.map (D.move (c.rep.val*z) (D.alignUnit M z c e a b rs ts)).toLinearMap = W := by
  have h := D.rep_aligns M U W z c hc
  rw [← hr,← ht,← D.primeCorrection_iff e a b] at h
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h
  rw [alignUnit,hu,← hr,← ht]
  exact D.primeCorrection_some e a b rs ts _ hu

end GI.Position.Batches.Context
