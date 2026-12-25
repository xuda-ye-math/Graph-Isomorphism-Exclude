module

public import Isomorphism.SingleExponential.Auxiliary.Central.Native

@[expose] public section

/-!
# Removing a scalar over a displayed native field

Find the pivot by testing native coordinates for zero. To divide the
matrix by the pivot, invert the matrix for multiplication by this field
element using the field table and ordinary prime elimination.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open scoped Native

namespace Native.Visible

variable {α : Type} {Γ : Formula.Context α} {K : α → Ground}
    {x : ∀ i, Native (K i)} (h : Native.Visible Γ x)

include h

theorem nativeLead (v : ∀ i, (x i).V) (hv : Word Γ (fun i => (x i).vector (v i)))
    (hn : ∀ i, v i ≠ 0) :
    Word Γ (fun i => (K i).scalar (Central.lead (x i).basis (v i) (hn i)).val) := by
  let n := fun i => (x i).m
  let r := fun i => Central.pivot (x i).basis (v i) (hn i)
  let good := fun i j => (x i).basis.repr (v i) j ≠ 0
  have hc := coordinate (x := fun z : Σ i, Fin (n i) => x z.1) (h.liftFin n)
    (fun z => v z.1) (hv.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have ht := bit_not (Nonunit.is_zero (Γ := Γ.bindFin n)
    (fun z => Coordinates.fromBasis (K z.1).e)
    (fun z => (x z.1).basis.repr (v z.1) z.2) hc)
  have hr := firstFin h.native (p := good) ht r
    (fun i => Central.nonzero _ _ _) (fun i j hj hne => hne (Central.first _ _ _ hj))
  exact h.coordinate v hv r hr

theorem scaledBasis (c : ∀ i, (K i).F) (hc : Word Γ (fun i => (K i).scalar (c i)))
    (j : ∀ i, Fin (x i).n) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (x i).vector (c i • (x i).b (j i))) := by
  have hr := h.field.entry (fun i => (j i).modNat) (Coeff.residue hj h.extension)
  have hp := h.field.mul c (fun i => (K i).e (j i).modNat) hc hr
  apply (h.scaledAxis _ hp (fun i => (j i).divNat) (Atom.Prime.divide hj h.extension)).congr
  intro i
  rw [(x i).prime_axis,mul_smul]

variable (hp : ∀ i, 0 < (x i).m)

include hp

theorem scalarMatrix (c : ∀ i, (K i).Fˣ) (hc : Word Γ (fun i => (K i).scalar (c i).val)) :
    Word Γ (fun i => (x i).op (Model.scale (c i) 1)) := by
  let n := fun i => (x i).n
  have hv := scaledBasis (x := fun z : Σ i, Fin (n i) => x z.1) (h.liftFin n)
    (fun z => (c z.1).val) (hc.liftFin n) Sigma.snd (Num.finIndex Γ n)
  apply (h.liftSpace hp).opPack (fun i => asEquiv (Model.scale (c i) 1))
  apply hv.congr
  intro z
  exact congrArg (x z.1).vector (Central.apply_scale 1 (c z.1) ((x z.1).b z.2)).symm

theorem canonical (u : ∀ i, ((x i).liftSpace (hp i)).operators) (hu : Word Γ (fun i => (x i).op (u i))) :
    Word Γ (fun i => (x i).op (Central.canon (x i).basis ((x i).zero (hp i)) (u i))) := by
  let c := fun i => Central.multiplier (x i).basis ((x i).zero (hp i)) (u i)
  have hv := (h.liftSpace hp).opEval u hu (fun i => (x i).basis ((x i).zero (hp i))) (h.axis (fun i => (x i).zero (hp i)) (Num.const Γ 0))
  have hc := h.nativeLead _ hv (fun i => Central.moving _ _ _)
  have hi := (h.liftSpace hp).opInv (fun i => Model.scale (c i) 1) (h.scalarMatrix hp c hc)
  apply ((h.liftSpace hp).opMul _ u hi hu).congr
  intro i
  simp only [Central.canon,Model.scale,c,mul_one,map_inv]

end Native.Visible

end GI.RAM.Auxiliary.SingleExponential.Lifts
