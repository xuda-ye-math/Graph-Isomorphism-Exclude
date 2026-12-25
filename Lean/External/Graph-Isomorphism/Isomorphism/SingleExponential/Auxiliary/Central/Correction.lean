module

public import GIMachine.Auxiliary.SingleExponential.Central.Correction
public import Isomorphism.SingleExponential.Auxiliary.Central.Orientation

@[expose] public section

/-!
# Computing signed products, brackets and conjugates

Only ordinary matrix arithmetic and one sign comparison are required
in each case. The multiplication and inversion formulas also work in
the temporary contexts used by the faithful permutation sift.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches

open scoped commutatorElement

namespace Problem

variable {α : Type} {Γ : Formula.Context α} {P : α → Problem}
    (h : Visible Γ (fun i => (P i).s))

include h

theorem mul (g t : ∀ i, (P i).v.G)
    (hg : Word Γ (fun i => (P i).model.tag (g i)))
    (ht : Word Γ (fun i => (P i).model.tag (t i))) :
    Word Γ (fun i => (P i).model.tag (g i * t i)) := by
  have hp := h.opMul (fun i => (P i).signed.matrix (g i))
    (fun i => (P i).signed.matrix (t i)) hg ht
  apply (h.orient _ hp).congr
  exact fun i => congrArg (P i).s.op ((P i).product _ _).symm

theorem inv (g : ∀ i, (P i).v.G) (hg : Word Γ (fun i => (P i).model.tag (g i))) :
    Word Γ (fun i => (P i).model.tag (g i)⁻¹) := by
  have hp := h.opInv (fun i => (P i).signed.matrix (g i)) hg
  apply (h.orient _ hp).congr
  exact fun i => congrArg (P i).s.op ((P i).inverse _).symm

theorem operations (hd : Num Γ (fun i => (P i).v.n)) :
    Evaluate.Operations Γ (fun i => (P i).model) where
  degree := hd
  capacity := h.opCap
  one := h.opOne.congr fun i => congrArg (P i).s.op (P i).signed.one.symm
  multiply Δ e r hr := mul (P := fun i => P (e i)) (h.pull (Δ := Δ) e r hr)
  invert Δ e r hr := inv (P := fun i => P (e i)) (h.pull (Δ := Δ) e r hr)

theorem commutator (g t : ∀ i, (P i).v.G) (a b : ∀ i, (P i).s.operators)
    (ga : ∀ i, Model.Matches (P i).ρ (g i) (a i))
    (tb : ∀ i, Model.Matches (P i).ρ (t i) (b i))
    (ha : Word Γ (fun i => (P i).s.op (a i)))
    (hb : Word Γ (fun i => (P i).s.op (b i))) :
    Word Γ (fun i => (P i).model.tag ⁅g i,t i⁆) := by
  have p := h.opMul _ _ (h.opMul _ _ (h.opMul a b ha hb) (h.opInv a ha)) (h.opInv b hb)
  apply (h.orient _ p).congr
  exact fun i => congrArg (P i).s.op ((P i).bracket _ _ _ _ (ga i) (tb i)).symm

theorem move (g t : ∀ i, (P i).v.G) (a : ∀ i, (P i).s.operators)
    (ga : ∀ i, Model.Matches (P i).ρ (g i) (a i))
    (ha : Word Γ (fun i => (P i).s.op (a i)))
    (ht : Word Γ (fun i => (P i).model.tag (t i))) :
    Word Γ (fun i => (P i).model.tag (g i * t i * (g i)⁻¹)) := by
  have p := h.opMul _ _ (h.opMul a (fun i => (P i).signed.matrix (t i)) ha ht) (h.opInv a ha)
  apply (h.orient _ p).congr
  exact fun i => congrArg (P i).s.op ((P i).conjugate _ _ _ (ga i)).symm

end Problem

end GI.RAM.Auxiliary.SingleExponential.Lifts
