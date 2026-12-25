module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Copy

@[expose] public section

/-!
# The coefficient and vector matrices

A coefficient acts on forms by precomposition. A vector acts
by evaluation followed by the copy map into the same kernel.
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

theorem pre (a : ∀ i, C i) (ha : Word Γ (fun i => vector (c i) (a i)))
    (f : ∀ i, (A i).forms)
    (hf : Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 (f i))) :
    Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 (((A i).coeff (a i)).unop (f i))) :=
  h.packForm _ ((h.leftAt a ha).thenMap (h.unroll f hf))

theorem coeffAt (a : ∀ i, C i) (ha : Word Γ (fun i => vector (c i) (a i))) :
    Word Γ (fun i => vector ((A i).matrixBasis (u i) (c i) (w i)).2 ((A i).coeff (a i))) := by
  let d := fun i => ((A i).formBasis (u i) (c i) (w i)).1
  apply h.operator
  exact (h.liftFin d).pre _ (ha.liftFin d) _
    ((h.forms.source.liftFin d).entry Sigma.snd (Num.finIndex Γ d))

theorem coeff : Map Γ c (fun i => ((A i).matrixBasis (u i) (c i) (w i)).2)
    (fun i => (A i).coeff.toLinearMap) := by
  have b := h.inclusion.source
  refine ⟨b,h.space,b.collect _ _ ?_⟩
  exact (h.liftFin m).coeffAt _ ((b.liftFin m).entry Sigma.snd (Num.finIndex Γ m))

theorem evaluateAt (x : ∀ i, U i) (hx : Word Γ (fun i => vector (u i) (x i)))
    (f : ∀ i, (A i).forms)
    (hf : Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 (f i))) :
    Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 (((A i).embed (x i)).unop (f i))) := by
  simp only [Augmented.embed_apply]
  exact h.copyAt _ (h.evaluate f hf x hx)

theorem embedAt (x : ∀ i, U i) (hx : Word Γ (fun i => vector (u i) (x i))) :
    Word Γ (fun i => vector ((A i).matrixBasis (u i) (c i) (w i)).2 ((A i).embed (x i))) := by
  let d := fun i => ((A i).formBasis (u i) (c i) (w i)).1
  apply h.operator
  exact (h.liftFin d).evaluateAt _ (hx.liftFin d) _
    ((h.forms.source.liftFin d).entry Sigma.snd (Num.finIndex Γ d))

theorem embed : Map Γ u (fun i => ((A i).matrixBasis (u i) (c i) (w i)).2)
    (fun i => (A i).embed) := by
  have b := h.proj.source
  refine ⟨b,h.space,b.collect _ _ ?_⟩
  exact (h.liftFin n).embedAt _ ((b.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

end Seen

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
