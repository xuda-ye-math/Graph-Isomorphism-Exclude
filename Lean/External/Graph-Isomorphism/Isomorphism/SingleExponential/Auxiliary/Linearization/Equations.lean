module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Input

@[expose] public section

/-!
# Writing the right-linearity equations

For each candidate linear form and coefficient, compare the
precomposition by the right action with postmultiplication by
the coefficient in the residue algebra. The discrepancy determines
one column of the system whose kernel is the space of forms.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM

namespace Seen

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m l : α → ℕ} [∀ i, Fact (p i).Prime]
    {W U : α → Type} [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod (p i)) (U i)]
    {C : ∀ i, Subalgebra (ZMod (p i)) (W i)}
    {A : ∀ i, Augmented (C i) (U i)}
    {u : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (U i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W i)}
    (h : Seen Γ A u c w)
include h

theorem equationAt (f : ∀ i, U i →ₗ[ZMod (p i)] W i) (hf : Map Γ u w f)
    (a : ∀ i, C i) (ha : Word Γ (fun i => vector (c i) (a i))) :
    Map Γ u w (fun i => (A i).difference (f i) (a i)) := by
  have b := h.proj.source
  refine ⟨b,h.inclusion.target,b.collect w _ ?_⟩
  have e := (b.liftFin n).entry Sigma.snd (Num.finIndex Γ n)
  have l := ((h.rightAt a ha).thenMap hf).liftFin n
  have r := (h.ring.liftFin n).mul _ _ ((hf.liftFin n).apply _ e)
    ((h.inclusion.apply a ha).liftFin n)
  simp only [Augmented.difference_apply]
  exact Elimination.sub_row (b.prime.liftFin n) (l.apply _ e) r

theorem systemAt (f : ∀ i, U i →ₗ[ZMod (p i)] W i) (hf : Map Γ u w f) :
    Map Γ c (fun i => Augmented.maps (u i) (w i)) (fun i => (A i).difference (f i)) := by
  have b := h.inclusion.source
  refine ⟨b,h.ringMaps,b.collect _ _ ?_⟩
  exact ((h.liftFin m).equationAt (fun z => f z.1) (hf.liftFin m)
    (fun z => c z.1 z.2) ((b.liftFin m).entry Sigma.snd (Num.finIndex Γ m))).packed

theorem systemVector (f : ∀ i, U i →ₗ[ZMod (p i)] W i)
    (hf : Word Γ (fun i => vector (Augmented.maps (u i) (w i)) (f i))) :
    Word Γ (fun i => vector (V := C i →ₗ[ZMod (p i)] U i →ₗ[ZMod (p i)] W i)
      (Augmented.system (u i) (c i) (w i)) ((A i).equations (f i))) :=
  (h.systemAt f (h.proj.source.linearMap h.inclusion.target f hf)).packed

theorem equations : Map (W := fun i => C i →ₗ[ZMod (p i)] U i →ₗ[ZMod (p i)] W i)
    Γ (fun i => Augmented.maps (u i) (w i)) (fun i => Augmented.system (u i) (c i) (w i))
    (fun i => (A i).equations) := by
  let d := fun i => l i*n i
  refine ⟨h.ringMaps,h.tests,h.ringMaps.collect _ _ ?_⟩
  exact (h.liftFin d).systemVector (fun z => Augmented.maps (u z.1) (w z.1) z.2)
    ((h.ringMaps.liftFin d).entry Sigma.snd (Num.finIndex Γ d))

end Seen

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
