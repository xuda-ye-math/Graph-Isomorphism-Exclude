module

public import Isomorphism.SingleExponential.Auxiliary.Site.Question

@[expose] public section

/-!
# Retaining one of the two original coefficients

The stored table was in opposite coordinates. Moving back to the
original coefficient and expanding in the singleton tower preserves
that table and its order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open GI.RAM.Quartic.Affine.Radical

private theorem keep_table {p m : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (b : Basis (Fin m) (ZMod p) Aᵐᵒᵖ) :
    GI.RAM.Quartic.Affine.Radical.table (expanded (b.map (opLinearEquiv (ZMod p)).symm)) =
      GI.RAM.Quartic.Affine.Radical.table b := by
  rw [expanded,Base.constants]
  have e : (b.map (opLinearEquiv (ZMod p)).symm).map (opLinearEquiv (ZMod p)) = b := by
    ext i
    rw [Basis.map_apply,Basis.map_apply,LinearEquiv.apply_symm_apply]
  rw [e]

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}

namespace Route.Visible

variable {z : ∀ i, (w i).Route} (h : Route.Visible Γ w z)
include h

theorem leftQuestion (t : ∀ i, (z i).Left)
    (hy : Word Γ (fun i => vector (w i).j.b (t i).target))
    (hc : Correction Γ (fun i => (w i).j.b) (fun i => (t i).basis.2)) :
    Question.Visible Γ w (fun i => (z i).leftQuestion (t i)) :=
  ⟨h.input,h.left,h.right,
    h.input.read.firstTable.congr (fun i => (keep_table (A := (w i).j.A) (w i).j.a).symm),
    BasisRAM.data h.input.read.first_size h.input.first,hc,hy⟩

theorem rightQuestion (t : ∀ i, (z i).Right)
    (hy : Word Γ (fun i => vector (w i).j.b (t i).target))
    (hc : Correction Γ (fun i => (w i).j.b) (fun i => (t i).basis.2)) :
    Question.Visible Γ w (fun i => (z i).rightQuestion (t i)) := by
  refine ⟨h.input,h.right,?_,
    h.input.read.secondTable.congr (fun i => (keep_table (A := (w i).j.B) (w i).j.c).symm),
    BasisRAM.data h.input.read.second_size h.input.second,hc,hy⟩
  apply Word.congr h.left
  intro i
  dsimp only [Route.rightQuestion]
  rw [compl_compl]

end Route.Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
