module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Products

@[expose] public section

/-!
# The bimodule action of the matched residue algebra

Use one computed lift through the projection for each coefficient.
The resulting two matrices act on the same ordered quotient basis.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

section

variable {F M : Type*} [Field F] [Ring M] [Algebra F M] {L : Layer F M}
    (s : L.Section) (c : L.base)

theorem first_action : s.actions.left c = L.onLeft (s.lift c) := rfl
theorem second_action : s.actions.post c = L.onRight (s.lift c) := rfl

end

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

theorem leftMatched (a : ∀ i, ((k i).stage (r i) (j i)).matched)
    (ha : Word Γ (fun i => vector ((k i).pairBasis (r i) (j i)).2 (a i))) :
    Map Γ (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).stage (r i) (j i)).onLeft (a i)) := by
  let n := fun i => ((k i).layerBasis (r i) (j i)).1
  have b := (h.cls hj).target
  refine ⟨b,b,b.collect _ _ ?_⟩
  exact (h.liftFin n).onLeft (hj.liftFin n) (fun z => a z.1)
    (ha.liftFin n) _ ((b.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

theorem leftAction (c : ∀ i, ((k i).stage (r i) (j i)).base)
    (hc : Word Γ (fun i => vector ((k i).baseBasis (r i) (j i)).2 (c i))) :
    Map Γ (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).sectionAt (r i) (j i)).actions.left (c i)) := by
  simp only [first_action]
  exact h.leftMatched hj (fun i => ((k i).sectionAt (r i) (j i)).lift (c i))
    (h.lookup hj c hc)

theorem rightMatched (a : ∀ i, ((k i).stage (r i) (j i)).matched)
    (ha : Word Γ (fun i => vector ((k i).pairBasis (r i) (j i)).2 (a i))) :
    Map Γ (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).stage (r i) (j i)).onRight (a i)) := by
  let n := fun i => ((k i).layerBasis (r i) (j i)).1
  have b := (h.cls hj).target
  refine ⟨b,b,b.collect _ _ ?_⟩
  exact (h.liftFin n).onRight (hj.liftFin n) (fun z => a z.1)
    (ha.liftFin n) _ ((b.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

theorem rightAction (c : ∀ i, ((k i).stage (r i) (j i)).base)
    (hc : Word Γ (fun i => vector ((k i).baseBasis (r i) (j i)).2 (c i))) :
    Map Γ (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).sectionAt (r i) (j i)).actions.post (c i)) := by
  simp only [second_action]
  exact h.rightMatched hj (fun i => ((k i).sectionAt (r i) (j i)).lift (c i))
    (h.lookup hj c hc)

theorem commutator (x : ∀ i, ((k i).stage (r i) (j i)).V)
    (hx : Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2 (x i))) :
    Map Γ (fun i => ((k i).pairBasis (r i) (j i)).2)
      (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).stage (r i) (j i)).linear (x i)) := by
  let n := fun i => ((k i).pairBasis (r i) (j i)).1
  have b := (h.pairs hj).source
  refine ⟨b,(h.cls hj).target,b.collect _ _ ?_⟩
  have ha := (b.liftFin n).entry Sigma.snd (Num.finIndex Γ n)
  have e := h.liftFin n
  exact Elimination.sub_row (b.prime.liftFin n)
    (e.onLeft (hj.liftFin n) _ ha _ (hx.liftFin n))
    (e.onRight (hj.liftFin n) _ ha _ (hx.liftFin n))

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
