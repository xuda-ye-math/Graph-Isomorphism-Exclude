module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Column
public import Isomorphism.SingleExponential.Auxiliary.Operators.Pairs

@[expose] public section

/-!
# Reading all the trials for a small invariant space

Each primitive label contributes one block of indicator columns,
its projected basis and the short-pair kernels. The same numbering
is used in the group action and in the simultaneous orbit tests.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM Equiv
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators.Escape

variable {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {X G F A : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Group (G i)] [∀ i, Field (F i)] [∀ i, Ring (A i)]
    [∀ i, Algebra (ZMod (p i)) (F i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Algebra (F i) (A i)] [∀ i, IsScalarTower (ZMod (p i)) (F i) (A i)]
    {d : ∀ i, Tables.Subset.Domain (X i)} {π : ∀ i, G i →* Perm (X i)}
    {ρ : ∀ i, G i →* A i ≃ₐ[F i] A i} {l : ∀ i, List (G i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Input Γ d π ρ l b)
include h

open GI.Auxiliary.SingleExponential.Operators

theorem pointCount : Num Γ (fun i => (points (d i)).length) :=
  (PaintRAM.count d h.degree h.budget).congr fun i => by simp [points]

omit h in
theorem pointIndex (d : ∀ i, Tables.Subset.Domain (X i)) (j : ∀ i, Fin (points (d i)).length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (PaintOrder.number (d i) ((points (d i)).get (j i))).val) := by
  apply hj.congr
  intro i
  generalize j i = t
  unfold points at t ⊢
  simp [List.get_eq_getElem]

variable [∀ i, Finite (A i)] [∀ i, IsSemisimpleRing (A i)]
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
variable [∀ i, Fintype (Label (A i))]

theorem columns (e : ∀ i, Label (A i)) (he : Num Γ (fun i => (number (b i) (e i)).val)) :
    Word Γ (fun i => matrix (b i) (indicators (d i) (π i) (ρ i) (e i))) := by
  let a := fun i => points (d i)
  let k := fun i => (a i).length
  let m := fun z : Σ i, Fin (k i) => k z.1
  let u := fun z : Σ i, Fin (k i) => (a z.1).get z.2
  let v := fun z : Σ i, Fin (m i) => (a z.1.1).get z.2
  let c := h.liftFin k
  have hu := pointIndex (Γ := Γ.bindFin k) (fun z => d z.1) Sigma.snd (Num.finIndex Γ k)
  have hv := pointIndex (Γ := (Γ.bindFin k).bindFin m) (fun z => d z.1.1) Sigma.snd (Num.finIndex _ m)
  have t := (c.liftFin m).indicator (fun z => e z.1.1) ((he.liftFin k).liftFin m)
    (fun z => u z.1) v (hu.liftFin m) hv
  exact restore (Archive.product (f := fun i => vector (b i)) a a
    (fun i z => column (ρ i) (π i) (e i) z.1 z.2) h.pointCount h.pointCount t)

theorem blockRows (j : ∀ i, Fin (values (b i)).length) (hj : Num Γ (fun i => (j i).val)) :
    let e := fun i => (values (b i)).get (j i)
    Word Γ (fun i => matrix (b i) (indicators (d i) (π i) (ρ i) (e i) ++
      cornerRows (b i) (e i) ++ pairs (d i) (π i) (h.faithful i) (b i) (ρ i) (e i))) := by
  let e := fun i => (values (b i)).get (j i)
  have he := h.atIndex j hj
  have hc := h.columns e (hj.congr fun i => congrArg Fin.val (number_get (b i) (j i)).symm)
  exact Elimination.append_rows (Elimination.append_rows hc (corner h.algebra e he))
    (h.shortPairs e he)

theorem trialRows :
    Word Γ (fun i => matrix (b i) (trials (d i) (π i) (h.faithful i) (b i) (ρ i))) := by
  let k := fun i => (values (b i)).length
  have t := (h.liftFin k).blockRows Sigma.snd (Num.finIndex Γ k)
  exact restore (Archive.flatMap (f := fun i => vector (b i)) (fun i => values (b i))
    (fun i e => indicators (d i) (π i) (ρ i) e ++ cornerRows (b i) e ++
      pairs (d i) (π i) (h.faithful i) (b i) (ρ i) e) h.count (archive (h.space.liftFin k) t))

end GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input
