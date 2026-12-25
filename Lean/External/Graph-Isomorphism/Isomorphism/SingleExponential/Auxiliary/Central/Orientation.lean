module

public import Isomorphism.SingleExponential.Auxiliary.Central.Operators
public import GIMachine.Quartic.Affine.Scalars.Coordinates
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Orienting a matrix by its first nonzero residue

The first row suffices for an invertible matrix. Compare one residue
with its negative, using the same convention even in characteristic two.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {x : α → Space} (h : Visible Γ x)

include h

theorem reference : Word Γ (fun i => (x i).vector ((x i).b (x i).first)) :=
  Nonunit.basis_row (fun i => (x i).b) (fun i => (x i).first)
    h.prime h.width (Num.const _ 0)

theorem lead (v : ∀ i, (x i).V) (hv : Word Γ (fun i => (x i).vector (v i)))
    (hn : ∀ i, v i ≠ 0) :
    Coeff Γ (fun i => (Central.lead (x i).b (v i) (hn i)).val) := by
  let n := fun i => (x i).n
  let r := fun i => Central.pivot (x i).b (v i) (hn i)
  let good := fun i j => (x i).b.repr (v i) j ≠ 0
  have hc := basis_residue (Γ := Γ.bindFin n) (p := fun z => (x z.1).p)
    (n := fun z => (x z.1).n) (V := fun z => (x z.1).V)
    (c := fun z => (x z.1).b) (v := fun z => v z.1) (r := Sigma.snd)
    (hv.liftFin n) (Num.finIndex Γ n)
  have ht : Num (Γ.bindFin n) (fun z => bit (good z.1 z.2)) := by
    apply (bit_not (bit_isZero hc.num)).congr
    intro z
    simp only [good,ne_eq,ZMod.val_eq_zero]
  have hr := firstFin h.width (p := good) ht r
    (fun i => Central.nonzero _ _ _) (fun i j hj hne => hne (Central.first _ _ _ hj))
  exact basis_residue (c := fun i => (x i).b) (v := v) hv (r := r) hr

theorem orient (u : ∀ i, (x i).operators) (hu : Word Γ (fun i => (x i).op (u i))) :
    Word Γ (fun i => (x i).op (Central.orient (x i).b (x i).first (u i))) := by
  have hr := h.lead _ (h.opEval u hu (fun i => (x i).b (x i).first) h.reference)
    (fun i => Central.image_ne _ _ _)
  apply (Word.iteLe hr.num (hr.neg h.prime).num hu (h.opNeg u hu)).congr
  intro i
  rw [Central.orient,Central.residue]
  split <;> rfl

end Visible

end GI.RAM.Auxiliary.SingleExponential.Lifts
