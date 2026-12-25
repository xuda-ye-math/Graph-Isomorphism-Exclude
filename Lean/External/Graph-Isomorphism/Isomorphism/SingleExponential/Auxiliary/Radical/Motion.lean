module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Products

@[expose] public section

/-!
# A motion on the translation quotient

A matched pair acts by inverse multiplication on the left and
ordinary multiplication on the right. Its defect is the result
of applying this rule to the unit and subtracting the unit.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

variable (g : ∀ i, ((k i).stage (r i) (j i)).motions)
    (hp : Word Γ (fun i => vector ((k i).current (r i))
      (((k i).stage (r i) (j i)).P (g i)).val))
    (hb : Word Γ (fun i => vector ((k i).current (r i))
      (((k i).stage (r i) (j i)).B (g i)).val))
include hp hb

theorem moving (x : ∀ i, ((k i).stage (r i) (j i)).V)
    (hx : Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2 (x i))) :
    Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2
      (((k i).stage (r i) (j i)).act (g i) (x i))) := by
  let u := fun i => (k i).liftLayer (r i) (j i) (x i)
  have hu := (h.upper hj).apply u ((h.liftLayer hj).apply x hx)
  have inv := BasisRAM.inverse h.current (fun i => ((k i).stage (r i) (j i)).B (g i)) hb
  let v := fun i => ((k i).stage (r i) (j i)).raw (g i) (u i)
  have hv := (h.upper hj).back (fun _ => Subtype.val_injective) v
    (h.current.mul _ _ (h.current.mul _ _ inv hu) hp)
  apply ((h.cls hj).apply v hv).congr
  intro i
  apply congrArg (vector ((k i).layerBasis (r i) (j i)).2)
  exact (((k i).stage (r i) (j i)).act_cls (g i) (u i)).symm.trans
    (congrArg (((k i).stage (r i) (j i)).act (g i))
      ((k i).liftLayer_right (r i) (j i) (x i)))

theorem motionMap :
    Map Γ (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).layerBasis (r i) (j i)).2)
      (fun i => ((k i).stage (r i) (j i)).act (g i)) := by
  let n := fun i => ((k i).layerBasis (r i) (j i)).1
  have b := (h.cls hj).target
  refine ⟨b,b,b.collect _ _ ?_⟩
  exact (h.liftFin n).moving (hj.liftFin n) (fun z => g z.1)
    (hp.liftFin n) (hb.liftFin n) _ ((b.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

theorem offset : Word Γ (fun i => vector ((k i).layerBasis (r i) (j i)).2
    (((k i).stage (r i) (j i)).offset (g i))) := by
  have inv := BasisRAM.inverse h.current (fun i => ((k i).stage (r i) (j i)).B (g i)) hb
  have hv := (h.upper hj).back (fun _ => Subtype.val_injective)
    (fun i => ((k i).stage (r i) (j i)).defect (g i))
    (Elimination.sub_row h.current.prime (h.current.mul _ _ inv hp) h.current.one)
  exact (h.cls hj).apply _ hv

omit hb hj in
theorem motionImage : Word Γ (fun i => vector ((k i).residueBasis (r i)).2
    (((k i).stage (r i) (j i)).image (g i)).val) := by
  simp only [Layer.image_P]
  exact h.residue.apply _ hp

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
