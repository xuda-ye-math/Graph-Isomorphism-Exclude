module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Permutation
public import GIMachine.Quartic.Field.Sum

@[expose] public section

/-!
# Indicator columns of the universal domain

Run the simultaneous orbit test against each numbered label. Summing
the selected primitive idempotents uses one prime-field sum for each
coordinate of the input basis.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM.Shown

open GI.RAM.Quartic Formula Module Elimination

theorem sum {α : Type} {Γ : Formula.Context α} {p n k : α → ℕ}
    [∀ i, Fact (p i).Prime] {V : α → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    (h : Shown Γ b) (hk : Num Γ k) (x : ∀ i, Fin (k i) → V i)
    (hx : Word (Γ.bindFin k) (fun z => vector (b z.1) (x z.1 z.2))) :
    Word Γ (fun i => vector (b i) (∑ j, x i j)) := by
  let c := fun i => (axes (b i)).tests
  let m := fun i => (c i).length
  let r := fun z : Σ i, Fin (m i) => k z.1
  let Δ := (Γ.bindFin m).bindFin r
  apply write_row h.width
  have hw : Word Δ (fun z => vector (b z.1.1) (x z.1.1 z.2)) := by
    apply hx.pull (Δ := Δ) (fun z => ⟨z.1.1,z.2⟩)
      (fun t => match t with | none => none | some s => some (some s))
    rintro (_|_) _ <;> rfl
  have hv := value_at (p := fun z : Σ i, Fin (r i) => p z.1.1)
    (V := fun z => V z.1.1) (cs := fun z => c z.1.1) (x := fun z => x z.1.1 z.2)
    hw (j := fun z => z.1.2) ((Num.finIndex Γ m).liftFin r)
  exact (Coeff.sum (h.prime.liftFin m) (hk.liftFin m)
    (x := fun z j => (c z.1).get z.2 (x z.1 j)) hv).congr fun z => by rw [map_sum]

end GI.RAM.Auxiliary.SingleExponential.BasisRAM.Shown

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

variable [∀ i, Finite (A i)] [∀ i, IsSemisimpleRing (A i)]
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.SingleExponential.Operators
open scoped Classical

variable (e : ∀ i, Label (A i)) (he : Num Γ (fun i => (number (b i) (e i)).val))
    (u v : ∀ i, Coloring.Domain (X i))
    (hu : Num Γ (fun i => (PaintOrder.number (d i) (u i)).val))
    (hv : Num Γ (fun i => (PaintOrder.number (d i) (v i)).val))
include he hu hv

theorem entry (j : ∀ i, Label (A i)) (hj : Num Γ (fun i => (number (b i) (j i)).val)) :
    Num Γ (fun i => bit (lit (ρ i) (π i) (e i) (u i) (v i) (j i))) := by
  apply (PaintRAM.row d π l h.degree h.budget h.perms h.top
    (fun i => action (b i) (ρ i)) h.count h.permutations
    (fun i => number (b i) (e i)) (fun i => number (b i) (j i)) u v he hj hu hv).congr
  intro i
  apply congrArg bit
  apply propext
  apply exists_congr
  intro r
  change (number (b i)).permCongr
    (GI.Auxiliary.SingleExponential.Operators.Escape.labels (ρ i) r)
    (number (b i) (e i)) = number (b i) (j i) ∧ _ ↔ _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]

theorem part (j : ∀ i, Fin (values (b i)).length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (b i) (if lit (ρ i) (π i) (e i) (u i) (v i)
      ((number (b i)).symm (j i)) then ((number (b i)).symm (j i)).val else 0)) := by
  have hm := h.entry e he u v hu hv (fun i => (number (b i)).symm (j i))
    (hj.congr fun i => congrArg Fin.val ((number (b i)).apply_symm_apply _).symm)
  apply (Word.iteEq hm (Num.const _ 1) (h.atIndex j hj) h.algebra.zero).congr
  intro i
  simp only [bit_eq]
  split <;> rfl

theorem indicator [∀ i, Fintype (Label (A i))] :
    Word Γ (fun i => vector (b i) (column (ρ i) (π i) (e i) (u i) (v i))) := by
  let k := fun i => (values (b i)).length
  let f := fun i (j : Label (A i)) => if lit (ρ i) (π i) (e i) (u i) (v i) j then j.val else 0
  have hp := (h.liftFin k).part (fun z => e z.1) (he.liftFin k)
    (fun z => u z.1) (fun z => v z.1) (hu.liftFin k) (hv.liftFin k) Sigma.snd (Num.finIndex Γ k)
  exact (h.space.sum h.count (fun i j => f i ((number (b i)).symm j)) hp).congr
    fun i => congrArg (vector (b i)) (Equiv.sum_comp (number (b i)).symm (f i))

end GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input
