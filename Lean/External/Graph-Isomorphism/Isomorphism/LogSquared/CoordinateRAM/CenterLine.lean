module

public import Isomorphism.LogSquared.CoordinateRAM.TranslationGrid

@[expose] public section

/-! # Read the constant coefficient and center a displayed direction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace ColumnPlay

open GI.LogSquared.Coordinates.Native.Descent
open GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Matrix Module
open scoped MatrixGroups

variable {B : α → Format} {m t j : α → ℕ}
    {v : ∀ i, Fin (t i) → (B i).K}

theorem natUnit (s : Supply Γ B) (hj : Num Γ j) :
    Scalar Γ B (fun i => j i • (1 : (B i).K)) := by
  apply (Scalar.sum s hj (fun i _ => (1 : (B i).K)) (s.lift j).unit).congr
  intro i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]

theorem constantLine (s : Supply Γ B) (hm : Num Γ (fun i => m i + 2)) (hj : Num Γ j) :
    Line Γ B (fun i => m i + 2) (fun i => constantTail (m i) (B i).K (j i)) :=
  line hm ((natUnit s hj).lift (fun i => m i+2))

variable [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (x : (B i).K), l i x = (show (B i).V from x) 0)

include base
theorem centerLine (s : Supply Γ B) (hm : Num Γ (fun i => m i+2))
    (x : ∀ i, Fin (m i+2) → (B i).K)
    (w : Line Γ B (fun i => m i+2) x) :
    Line Γ B (fun i => m i+2) (fun i => centered (l i) (x i)) := by
  let d := fun i => m i + 2
  have h := w.get (fun _ => 0) (Num.const Γ 0)
  have a : Num Γ (fun i => (l i (x i 0)).val) := by
    have v := GI.RAM.Quartic.Affine.Radical.vector_at
      (v := fun i => (show (B i).V from x i 0)) h.value (fun _ => 0) (Num.const Γ 0)
    exact v.num.congr fun i => congrArg ZMod.val (base i (x i 0)).symm
  exact line hm (w.entries.sub ((natUnit s a).lift d) (s.lift d))

end ColumnPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
