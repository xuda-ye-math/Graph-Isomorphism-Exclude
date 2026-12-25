module

public import GIReduce.Auxiliary.SingleExponential.Operators.External
public import Isomorphism.SingleExponential.Auxiliary.Operators.Output
public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber

@[expose] public section

/-!
# Small-space search with two ambient subalgebras

The input for the second algebra is any prime-coordinate spanning list.
Take its linear preimage in the first algebra and run the same trial
search. The resulting seed is used directly by `embedding`, `one`
and `generators`.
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

variable {m : α → ℕ} (a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (F i))
    (ha : Word Γ (fun i => matrix (b i) (scalarRows (a i) (A i))))
include ha

variable [∀ i, Finite (A i)] [∀ i, IsSemisimpleRing (A i)] [∀ i, Fintype (Label (A i))]
    {k : α → ℕ} {W : α → Type} [∀ i, Ring (W i)] [∀ i, Algebra (F i) (W i)]
    [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, IsScalarTower (ZMod (p i)) (F i) (W i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (W i)}

theorem ambient (f : ∀ i, A i →ₐ[F i] W i)
    (hf : Map Γ b c (fun i => (f i).toLinearMap.restrictScalars (ZMod (p i))))
    (J : ∀ i, Subalgebra (F i) (W i))
    (x : ∀ i, List (W i))
    (eq : ∀ i, rowSpan (ZMod (p i)) (x i) = (J i).toSubmodule.restrictScalars (ZMod (p i)))
    (hx : Word Γ (fun i => matrix (c i) (x i)))
    (hp : ∀ i, ¬ (f i).range ≤ J i) :
    Word Γ (fun i => vector (b i)
      (external (f i) (J i) (d i) (π i) (h.faithful i) (b i) (ρ i) (hp i))) := by
  refine h.choose a ha (fun i => (J i).comap (f i)) _ ?_ (hf.fiber x hx)
    (fun i => proper (f i) (J i) (hp i))
  intro i
  rw [GI.Auxiliary.Common.Fiber.span,eq]
  rfl

end GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input
