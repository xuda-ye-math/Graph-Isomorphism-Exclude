module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Embed
public import GITheory.Auxiliary.SingleExponential.Linearization.Representation

@[expose] public section

/-!
# Moving forms using the displayed forward matrix

Solve against the forward matrix to obtain the action of the inverse
label on the argument. Only the forward residue is needed to move
the value, so the given choice of lift is used throughout.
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

variable {H : α → Type} [∀ i, Group (H i)]
    (T : ∀ i, (A i).Action (H i)) (g : ∀ i, H i)
    (hm : Map Γ u u (fun i => (T i).move (g i)))
    (hr : Word Γ (fun i => vector (w i) ((T i).residue (g i)).val))
include hm

omit h in
theorem backward : Map Γ u u (fun i => (T i).move (g i)⁻¹) := by
  apply hm.inverseMap
  · intro i x
    rw [← (T i).mul,mul_inv_cancel,(T i).one]
  intro i x
  rw [← (T i).mul,inv_mul_cancel,(T i).one]

include hr

theorem transform (f : ∀ i, (A i).forms)
    (hf : Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 (f i))) :
    Word Γ (fun i => vector ((A i).formBasis (u i) (c i) (w i)).2 ((T i).transform (g i) (f i))) := by
  apply h.packForm
  have v := (backward T g hm).thenMap (h.unroll f hf)
  refine ⟨v.source,v.target,v.source.collect _ _ ?_⟩
  simp only [Augmented.Action.apply]
  exact (h.ring.liftFin n).mul _ _
    ((v.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)) (hr.liftFin n)

theorem matrix : Word Γ (fun i => vector ((A i).matrixBasis (u i) (c i) (w i)).2 ((T i).matrix (g i)).val) := by
  let d := fun i => ((A i).formBasis (u i) (c i) (w i)).1
  apply h.operator
  simp only [Augmented.Action.value,unop_op]
  exact (h.liftFin d).transform (H := fun z => H z.1)
    (fun z => T z.1) (fun z => g z.1) (hm.liftFin d) (hr.liftFin d) _
    ((h.forms.source.liftFin d).entry Sigma.snd (Num.finIndex Γ d))

end Seen

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
