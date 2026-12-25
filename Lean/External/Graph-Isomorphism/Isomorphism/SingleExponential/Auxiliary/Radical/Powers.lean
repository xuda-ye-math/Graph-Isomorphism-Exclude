module

public import Isomorphism.SingleExponential.Auxiliary.History.Residue
public import Isomorphism.SingleExponential.Auxiliary.Basis.Products

@[expose] public section

/-!
# Radical powers in the coordinates of a balanced record

Each iteration multiplies the displayed rows by the original radical
and reduces the resulting product list before saving the new power.
The quotient map uses the representatives chosen by the layer test.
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

theorem power {j : α → ℕ} (hj : Num Γ j) :
    Word Γ (fun i => matrix ((k i).current (r i))
      (Lists.power ((k i).current (r i)) (k i).d (j i))) := by
  let l := fun i n => Lists.power ((k i).current (r i)) (k i).d n
  let v := fun i n => matrix ((k i).current (r i)) (l i n)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun t => v t.1 t.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have init : Word Γ (fun i => v i 0) := h.radical
  have cur : Word Δ (fun t => v t.1 t.2) := Word.input Δ none
  have b := h.current.weaken inc
  have step := basisRows b _ (products b (fun t => l t.1 t.2) _ cur (h.radical.weaken inc))
  refine Word.iterate (v := v) init hj step
    (Elimination.capacity_num h.current.prime h.current.size h.current.width) ?_
  intro i n _
  have e := Lists.power_size ((k i).current (r i)) (k i).d n
  exact (Elimination.rows_length _ _).trans
    (Nat.add_le_add (Nat.add_le_add_right e _) (Nat.mul_le_mul_right _ e))

variable {j : α → ℕ} (hj : Num Γ j)
include hj

theorem upper : Map Γ
    (fun i => (((k i).stage (r i) (j i)).upper (k i).d ((k i).current (r i))).2)
    (fun i => (k i).current (r i))
    (fun i => ((k i).stage (r i) (j i)).U.subtype) :=
  h.map.source.embedded (fun i => ((k i).stage (r i) (j i)).U) _
    (fun i => Lists.power_span ((k i).current (r i)) (k i).d (j i)) (h.power hj)

theorem before : Map Γ (fun i => (k i).current (r i))
    (fun i => (Layer.System.currentBasis (L := (k i).stage (r i) (j i))
      (k i).d ((k i).current (r i))).2)
    (fun i => ((k i).stage (r i) (j i)).before.toLinearMap) :=
  BasisRAM.Quotient.projection h.map.source _
    (fun i => Lists.power_span ((k i).current (r i)) (k i).d (j i)) (h.power hj)

theorem quotient : Nonunit.Visible Γ
    (fun i => (Layer.System.currentBasis (L := (k i).stage (r i) (j i))
      (k i).d ((k i).current (r i))).2) :=
  Map.quotient (fun i => ((k i).stage (r i) (j i)).before)
    (fun _ => Ideal.Quotient.mkₐ_surjective _ _) (h.before hj) h.current

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
