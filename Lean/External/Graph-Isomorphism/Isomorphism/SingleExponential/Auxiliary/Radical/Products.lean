module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Translations

@[expose] public section

/-!
# Evaluating the two matched actions on the quotient

Choose the computed normal representative in the radical power,
multiply by the indicated endpoint of the matched pair and return
the class of the resulting vector.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

theorem Equation.liftLayer_right (k : Equation) (r : k.Ready) (j : ℕ)
    (x : (k.stage r j).V) :
    (k.stage r j).cls (k.liftLayer r j x) = x :=
  Space.right _ _ _ x

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

theorem onLeft (a : ∀ i, ((k i).stage (r i) (j i)).matched)
    (ha : Word Γ (fun i => vector ((k i).pairBasis (r i) (j i)).2 (a i)))
    (x : ∀ i, ((k i).stage (r i) (j i)).V)
    (hx : Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2 (x i))) :
    Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2
      (((k i).stage (r i) (j i)).onLeft (a i) (x i))) := by
  let u := fun i => (k i).liftLayer (r i) (j i) (x i)
  have hu := (h.upper hj).apply u ((h.liftLayer hj).apply x hx)
  have hp := (parts h.map.source ((h.pairs hj).apply a ha)).1
  let v := fun i => ((k i).stage (r i) (j i)).pre (a i).val.1 (u i)
  have hv := (h.upper hj).back (fun _ => Subtype.val_injective) v (h.current.mul _ _ hp hu)
  apply ((h.cls hj).apply v hv).congr
  intro i
  apply congrArg (vector ((k i).layerBasis (r i) (j i)).2)
  exact (((k i).stage (r i) (j i)).onLeft_cls (a i) (u i)).symm.trans
    (congrArg (((k i).stage (r i) (j i)).onLeft (a i))
      ((k i).liftLayer_right (r i) (j i) (x i)))

theorem onRight (a : ∀ i, ((k i).stage (r i) (j i)).matched)
    (ha : Word Γ (fun i => vector ((k i).pairBasis (r i) (j i)).2 (a i)))
    (x : ∀ i, ((k i).stage (r i) (j i)).V)
    (hx : Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2 (x i))) :
    Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2
      (((k i).stage (r i) (j i)).onRight (a i) (x i))) := by
  let u := fun i => (k i).liftLayer (r i) (j i) (x i)
  have hu := (h.upper hj).apply u ((h.liftLayer hj).apply x hx)
  have hp := (parts h.map.source ((h.pairs hj).apply a ha)).2
  let v := fun i => ((k i).stage (r i) (j i)).post (a i).val.2 (u i)
  have hv := (h.upper hj).back (fun _ => Subtype.val_injective) v (h.current.mul _ _ hu hp)
  apply ((h.cls hj).apply v hv).congr
  intro i
  apply congrArg (vector ((k i).layerBasis (r i) (j i)).2)
  exact (((k i).stage (r i) (j i)).onRight_cls (a i) (u i)).symm.trans
    (congrArg (((k i).stage (r i) (j i)).onRight (a i))
      ((k i).liftLayer_right (r i) (j i) (x i)))

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
