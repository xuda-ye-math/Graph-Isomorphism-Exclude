module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Maps
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Rectangular
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Conjugate

@[expose] public section

/-!
# Rectangular linear maps as single vectors

The fast index addresses the source basis. The slow index addresses
the corresponding coordinate of the image. This is the order used
by the shift equations on a matched ring.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

variable {α : Type} {Γ : Formula.Context α}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {U V : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod (p i)) (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (U i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (V i)}
    {T : ∀ i, U i →ₗ[ZMod (p i)] V i}

theorem Shown.linear (ha : Shown Γ a) (hb : Shown Γ b) :
    Shown Γ (fun i => EvaluationRAM.Rectangle.basis (a i) (b i)) :=
  ⟨ha.prime,hb.size.mul ha.size⟩

theorem Map.coordinate (h : Map Γ a b T)
    (j : ∀ i, Fin (m i * n i)) (hj : Num Γ (fun i => (j i).val)) :
    Coeff Γ (fun i => (EvaluationRAM.Rectangle.basis (a i) (b i)).repr (T i) (j i)) := by
  obtain ⟨hr,hc⟩ := RestoreRAM.indices h.source.size j hj
  have e := h.atBasis (fun i => (j i).modNat) hc
  simp only [EvaluationRAM.Rectangle.entry]
  exact basis_residue (c := b) (r := fun i => (j i).divNat) e hr

theorem Map.packed (h : Map Γ a b T) :
    Word Γ (fun i => vector (EvaluationRAM.Rectangle.basis (a i) (b i)) (T i)) := by
  let d := fun i => m i*n i
  exact pack_residues (fun i => EvaluationRAM.Rectangle.basis (a i) (b i))
    T (h.target.size.mul h.source.size) ((h.liftFin d).coordinate Sigma.snd (Num.finIndex Γ d))

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
