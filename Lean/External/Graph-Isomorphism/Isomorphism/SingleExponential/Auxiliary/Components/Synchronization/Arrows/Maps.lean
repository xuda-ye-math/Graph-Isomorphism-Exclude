module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Unpack
public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring
public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Transfer

@[expose] public section

/-!
# Coordinate changes in the comparison corner

Read an algebra equivalence backwards by solving its injective
linear map. For an inner automorphism only the unit and the ambient
multiplication table are needed.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open GI.Auxiliary.SingleExponential.Components
open Formula First GI.RAM.Quartic GI.FiniteAlgebra Module

variable {α : Type} {Γ : Formula.Context α} {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {A B : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Ring (B i)] [∀ i, Algebra (ZMod (p i)) (B i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (B i)}

theorem Map.symm (e : ∀ i, A i ≃ₐ[ZMod (p i)] B i)
    (h : Map Γ a b (fun i => (e i).toLinearMap)) :
    Map Γ b a (fun i => (e i).symm.toLinearMap) :=
  h.inverseMap (fun i => (e i).symm.toLinearMap)
    (fun i => (e i).symm_apply_apply) (fun i => (e i).apply_symm_apply)

theorem inner (h : Nonunit.Visible Γ a) (u : ∀ i, (A i)ˣ)
    (hu : Word Γ (fun i => vector (a i) (u i).val)) :
    Map Γ a a (fun i => (Ideals.inner (ZMod (p i)) (u i)).toLinearMap) := by
  have s : Shown Γ a := ⟨h.prime,h.size⟩
  have hi := inverse h u hu
  have d := h.liftFin n
  refine ⟨s, s, s.collect a (fun i => Ideals.inner (ZMod (p i)) (u i)) ?_⟩
  exact d.mul _ _ (d.mul _ _ (hu.liftFin n)
    ((s.liftFin n).entry Sigma.snd (Num.finIndex Γ n))) (hi.liftFin n)

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
