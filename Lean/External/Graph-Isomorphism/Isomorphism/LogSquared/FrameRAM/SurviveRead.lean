module

public import Isomorphism.LogSquared.FrameRAM.SurviveOrder

@[expose] public section

/-! # Enumerate the retained positions using the parent mask -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.ClassPlay
namespace Survive
variable {a : α → Node} {l : ∀ i, List (a i).v.P.I} {B : ∀ i, Finset (a i).v.P.I}

abbrev Listed (Γ : Formula.Context α) {a : α → Node}
    (l : ∀ i, List (a i).v.P.I) (B : ∀ i, Finset (a i).v.P.I) :=
  Archive.Visible Γ (fun _ => number) (fun i => kept (l i) (B i))

theorem listed (h : Node.Weights Γ a l) (m : Node.Mask Γ a l B) : Listed Γ l B := by
  let k := fun i => (l i).length
  apply keep_positions h.count
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply (bit_not (m inc Sigma.snd (Num.finIndex Γ k))).congr
  intro i
  simp only [stays,decide_eq_true_eq]

variable (s : Listed (a := a) Γ l B)
include s

theorem size : Num Γ (fun i => (order (l i) (B i)).length) :=
  s.count.congr fun _ => List.length_ofFn.symm

theorem lookup (j : ∀ i, Fin (order (l i) (B i)).length)
    (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (old (l i) (B i) (j i)).val) :=
  (s.get (fun i => slot (l i) (B i) (j i)) hj).headField.congr fun _ => field_zero _ _

end Survive

end GI.LogSquared.FrameRAM
end
