module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Forms

@[expose] public section

/-!
# The residue copy inside the space of forms

The distinguished point reads the argument of the copy map.
Evaluating a matrix on the copy of one and then reading the
result realizes the residue projection on the full matrix space.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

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

theorem copyAt (y : ∀ i, W i) (hy : Word Γ (fun i => vector (w i) (y i))) :
    Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 ((A i).copy (y i))) := by
  apply h.packForm
  have p := h.proj.thenMap h.inclusion
  refine ⟨p.source,p.target,p.source.collect _ _ ?_⟩
  simp only [Augmented.copy_apply]
  exact (h.ring.liftFin n).mul _ _ (hy.liftFin n)
    ((p.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))

theorem copy : Map Γ w (fun i => ((A i).formBasis (u i) (c i) (w i)).2) (fun i => (A i).copy) := by
  have b := h.inclusion.target
  refine ⟨b,h.forms.source,b.collect _ _ ?_⟩
  exact (h.liftFin l).copyAt _ ((b.liftFin l).entry Sigma.snd (Num.finIndex Γ l))

theorem readAt (M : ∀ i, (A i).ambient)
    (hM : Word Γ (fun i => vector ((A i).matrixBasis (u i) (c i) (w i)).2 (M i))) :
    Word Γ (fun i => vector (w i) ((A i).read (M i))) := by
  have e := h.onForm M hM (fun i => (A i).copy 1) (h.copyAt _ h.ring.one)
  exact h.evaluate _ e _ h.point

theorem read : Map Γ (fun i => ((A i).matrixBasis (u i) (c i) (w i)).2) w
    (fun i => (A i).read) := by
  let d := fun i => ((A i).matrixBasis (u i) (c i) (w i)).1
  refine ⟨h.space,h.inclusion.target,h.space.collect _ _ ?_⟩
  exact (h.liftFin d).readAt _ ((h.space.liftFin d).entry Sigma.snd (Num.finIndex Γ d))

theorem operator (M : ∀ i, (A i).ambient)
    (hm : Word (Γ.bindFin fun i => ((A i).formBasis (u i) (c i) (w i)).1)
      (fun z => vector ((A z.1).formBasis (u z.1) (c z.1) (w z.1)).2
        ((M z.1).unop (((A z.1).formBasis (u z.1) (c z.1) (w z.1)).2 z.2)))) :
    Word Γ (fun i => vector ((A i).matrixBasis (u i) (c i) (w i)).2 (M i)) :=
  h.forms.source.pack M (h.forms.source.collect _ (fun i => (M i).unop) hm)

end Seen

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
