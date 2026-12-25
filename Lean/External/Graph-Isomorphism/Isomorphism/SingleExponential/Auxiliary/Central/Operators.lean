module

public import GIMachine.Auxiliary.SingleExponential.Central.Space
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Canonical.Lists

@[expose] public section

/-!
# Physical matrix operations on lifts

Keep all matrices in the prime basis of the displayed input. To multiply
lifts in row order, evaluate the second matrix on each row of the first.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches

open First.Quartic.Inflation.Affine.Mixed Elimination

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {x : α → Space} (h : Visible Γ x)

include h

theorem opCap : Num Γ (fun i => (x i).opCap) := capacity_num h.prime h.width h.width

theorem opPack (f : ∀ i, (x i).V → (x i).V)
    (hf : Word (Γ.bindFin fun i => (x i).n)
      (fun z => (x z.1).vector (f z.1 ((x z.1).b z.2)))) :
    Word Γ (fun i => (x i).matrix (f i)) :=
  (Standard.columns (fun i => (x i).b) h.width (fun i => (x i).columns) f hf).congr
    fun i => ((x i).matrix_rows _).symm

omit h in
theorem opRows (u : ∀ i, (x i).operators) (hu : Word Γ (fun i => (x i).op (u i))) :
    Word Γ (fun i => rows (x i).columns ((x i).axes.gens.map (asEquiv (u i)))) :=
  hu.congr fun i => (x i).matrix_rows _

theorem opOne : Word Γ (fun i => (x i).op 1) := by
  apply (Nonunit.basis_rows (fun i => (x i).b) h.prime h.width).congr
  intro i
  rfl

theorem opEval (u : ∀ i, (x i).operators) (hu : Word Γ (fun i => (x i).op (u i)))
    (v : ∀ i, (x i).V) (hv : Word Γ (fun i => (x i).vector (v i))) :
    Word Γ (fun i => (x i).vector (push (v i) (u i))) :=
  let width := Nonunit.basis_width (fun i => (x i).b) h.width
  Operators.eval (fun i => (x i).axes) (fun i => (x i).columns)
    (fun i => ((x i).linear (u i)).toLinearMap) v
    h.prime width width (Nonunit.basis_rows (fun i => (x i).b) h.prime h.width)
    (opRows u hu) hv

theorem opBasis :
    Word (Γ.bindFin fun i => (x i).n) (fun z => (x z.1).vector ((x z.1).b z.2)) := by
  let m := fun i => (x i).n
  exact Nonunit.basis_row (α := Σ i, Fin (m i)) (Γ := Γ.bindFin m)
    (p := fun z => (x z.1).p) (V := fun z => (x z.1).V) (n := fun z => (x z.1).n)
    (fun z => (x z.1).b) Sigma.snd (h.prime.liftFin m) (h.width.liftFin m) (Num.finIndex Γ m)

theorem opSolve (u : ∀ i, (x i).operators) (hu : Word Γ (fun i => (x i).op (u i)))
    (v : ∀ i, (x i).V) (hv : Word Γ (fun i => (x i).vector (v i))) :
    Word Γ (fun i => (x i).vector (push (v i) (u i)⁻¹)) :=
  let width := Nonunit.basis_width (fun i => (x i).b) h.width
  Operators.inverse (fun i => (x i).axes) (fun i => (x i).axes)
    (fun i => (x i).linear (u i)) v h.prime width width
    (Nonunit.basis_rows (fun i => (x i).b) h.prime h.width) (opRows u hu) hv

theorem opInv (u : ∀ i, (x i).operators) (hu : Word Γ (fun i => (x i).op (u i))) :
    Word Γ (fun i => (x i).op (u i)⁻¹) := by
  let m := fun i => (x i).n
  exact h.opPack (fun i => asEquiv (u i)⁻¹) ((h.liftFin m).opSolve (fun z => u z.1)
    (hu.liftFin m) (fun z => (x z.1).b z.2) h.opBasis)

theorem opImages (u : ∀ i, (x i).operators) (hu : Word Γ (fun i => (x i).op (u i))) :
    Word (Γ.bindFin fun i => (x i).n)
      (fun z => (x z.1).vector (push ((x z.1).b z.2) (u z.1))) := by
  let m := fun i => (x i).n
  have a := h.liftFin m
  exact a.opEval (fun z => u z.1) (hu.liftFin m) (fun z => (x z.1).b z.2)
    (h.opBasis)

theorem opMul (u v : ∀ i, (x i).operators) (hu : Word Γ (fun i => (x i).op (u i)))
    (hv : Word Γ (fun i => (x i).op (v i))) :
    Word Γ (fun i => (x i).op (u i * v i)) := by
  let m := fun i => (x i).n
  exact h.opPack (fun i => asEquiv (u i * v i)) ((h.liftFin m).opEval (fun z => v z.1)
    (hv.liftFin m) (fun z => push ((x z.1).b z.2) (u z.1)) (h.opImages u hu))

theorem opNeg (u : ∀ i, (x i).operators) (hu : Word Γ (fun i => (x i).op (u i))) :
    Word Γ (fun i => (x i).op (-(u i))) :=
  h.opPack (fun i => asEquiv (-(u i))) (neg_row (h.prime.liftFin _) (h.opImages u hu))

end Visible

end GI.RAM.Auxiliary.SingleExponential.Lifts
