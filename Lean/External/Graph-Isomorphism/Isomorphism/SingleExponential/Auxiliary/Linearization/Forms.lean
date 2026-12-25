module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Equations

@[expose] public section

/-!
# Computing and evaluating right-linear forms

Recover the canonical basis by a linear preimage. A form is read
from its row in that basis and evaluated by the resulting rectangular
matrix. A supplied matrix known to be a form can also be packed into
its coordinates in the kernel.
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

theorem rows : Word Γ (fun i => matrix (Augmented.maps (u i) (w i))
    ((A i).formRows (u i) (c i) (w i))) :=
  h.equations.fiber (fun _ => []) (Elimination.empty _)

theorem forms : Map Γ (fun i => ((A i).formBasis (u i) (c i) (w i)).2)
    (fun i => Augmented.maps (u i) (w i)) (fun i => (A i).forms.subtype) :=
  h.ringMaps.embedded (fun i => (A i).forms) _
    (fun i => (A i).form_span (u i) (c i) (w i)) h.rows

theorem ambient : Nonunit.Visible Γ (fun i => ((A i).matrixBasis (u i) (c i) (w i)).2) :=
  h.forms.source.endRing

theorem space : Shown Γ (fun i => ((A i).matrixBasis (u i) (c i) (w i)).2) :=
  h.forms.source.endBasis

theorem unroll (f : ∀ i, (A i).forms)
    (hf : Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 (f i))) :
    Map Γ u w (fun i => (f i).val) :=
  h.proj.source.linearMap h.inclusion.target _ (h.forms.apply f hf)

theorem packForm (f : ∀ i, (A i).forms)
    (hf : Map Γ u w (fun i => (f i).val)) :
    Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 (f i)) :=
  h.forms.back (fun _ => Subtype.val_injective) f hf.packed

theorem evaluate (f : ∀ i, (A i).forms)
    (hf : Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 (f i)))
    (x : ∀ i, U i) (hx : Word Γ (fun i => vector (u i) (x i))) :
    Word Γ (fun i => vector (w i) ((f i).val (x i))) :=
  (h.unroll f hf).apply x hx

theorem onForm (M : ∀ i, (A i).ambient)
    (hM : Word Γ (fun i => vector ((A i).matrixBasis (u i) (c i) (w i)).2 (M i)))
    (f : ∀ i, (A i).forms)
    (hf : Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 (f i))) :
    Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 ((M i).unop (f i))) :=
  h.forms.source.eval M hM f hf

end Seen

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
