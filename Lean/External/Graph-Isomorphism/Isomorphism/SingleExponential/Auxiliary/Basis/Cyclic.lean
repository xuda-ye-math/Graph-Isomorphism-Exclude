module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Pair
public import GIReduce.Algebra.Finite.CyclicUnit

@[expose] public section

/-!
# Cyclic transport and unit lifts

The same two-equation procedure handles transport of one vector
and recovery of a unit across a coefficient quotient. In the quotient
application the inverse of the input unit is computed from its value.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b)
include h

section

variable {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, Module (A i)ᵐᵒᵖ (V i)] [∀ i, IsScalarTower (ZMod (p i)) (A i)ᵐᵒᵖ (V i)]
    (c : ∀ i, Coordinates (ZMod (p i)) (V i)) (x y : ∀ i, V i)
    (hx : Word Γ (fun i => Elimination.row (c i).tests (x i)))
    (hy : Word Γ (fun i => Elimination.row (c i).tests (y i)))
    (hl : Word Γ (fun i => Elimination.rows (c i).tests (cyclicRows (b i) (x i))))
    (hr : Word Γ (fun i => Elimination.rows (c i).tests (cyclicRows (b i) (y i))))

include hx hy hl hr

theorem cyclicUnit : Word Γ (fun i => unitCode (b i)
    (GI.FiniteAlgebra.cyclicUnit (Double.Base.prime (p i)) (b i) (c i) (x i) (y i))) :=
  solvePair h c (fun i => cyclicMap (ZMod (p i)) (A i) (x i))
    (fun i => cyclicMap (ZMod (p i)) (A i) (y i)) y x hl hr hy hx

end

variable {m : α → ℕ} {B : α → Type} [∀ i, Ring (B i)] [∀ i, Algebra (ZMod (p i)) (B i)]
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (B i)}
    (hc : Nonunit.Visible Γ c)
    (π : ∀ i, A i →ₐ[ZMod (p i)] B i)
    (ht : Word Γ (fun i => columns (b i) (c i) (π i)))
    (u : ∀ i, (B i)ˣ) (hu : Word Γ (fun i => vector (c i) (u i).val))

include hc ht hu

theorem tryLiftUnit : Word Γ (fun i => unitCode (b i)
    (GI.FiniteAlgebra.tryLiftUnit (Double.Base.prime (p i)) (b i) (axes (c i)) (π i) (u i))) :=
  solvePair h (fun i => axes (c i)) (fun i => (π i).toLinearMap)
    (fun i => (π i).toLinearMap) (fun i => (u i).val) (fun i => ((u i)⁻¹).val)
    ht ht hu (inverse hc u hu)

theorem liftUnit : Word Γ (fun i => vector (b i)
    (GI.FiniteAlgebra.liftUnit (Double.Base.prime (p i)) (b i) (axes (c i)) (π i) (u i)).val) := by
  let z := fun i =>
    GI.FiniteAlgebra.tryLiftUnit (Double.Base.prime (p i)) (b i) (axes (c i)) (π i) (u i)
  change Word Γ (fun i => vector (b i) ((z i).getD 1).val)
  apply by_unit (b := b) (q := z) (tryLiftUnit h hc π ht u hu)
  · intro β e he
    exact (h.one.reindex e).congr fun j => by rw [he]; rfl
  intro β e x he hx
  exact hx.congr fun j => by rw [he]; rfl

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
