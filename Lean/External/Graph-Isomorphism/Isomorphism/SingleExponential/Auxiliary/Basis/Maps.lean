module

public import Isomorphism.SingleExponential.Auxiliary.Basis.View

@[expose] public section

/-!
# Linear maps from their ordered columns

Inclusions support both conversion directions. The map of a subspace
basis can also be computed by canonical elimination on spanning rows.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {m : α → ℕ} {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]

structure Map (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (W i)) (T : ∀ i, V i →ₗ[ZMod (p i)] W i) : Prop where
  source : Shown Γ b
  target : Shown Γ c
  images : Word Γ (fun i => columns (b i) (c i) (T i))

variable {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (W i)}

namespace Shown

variable (h : Shown Γ b)
include h

theorem collect (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (W i))
    (T : ∀ i, V i → W i)
    (ht : Word (Γ.bindFin n) (fun z => vector (c z.1) (T z.1 (b z.1 z.2)))) :
    Word Γ (fun i => columns (b i) (c i) (T i)) :=
  Standard.columns b h.size (fun i => (axes (c i)).tests) T ht

theorem canonical (l : ∀ i, List (V i))
    (hl : Word Γ (fun i => matrix (b i) (l i))) :
    Word Γ (fun i => matrix (b i) (canonicalBasisRows (l i) (b i))) :=
  Standard.canonical b h.prime h.size l hl

theorem embedded (U : ∀ i, Submodule (ZMod (p i)) (V i))
    (l : ∀ i, List (V i)) (e : ∀ i, rowSpan (ZMod (p i)) (l i) = U i)
    (hl : Word Γ (fun i => matrix (b i) (l i))) :
    Map Γ (fun i => (explicitBasis (b i) (U i) (l i) (e i)).2) b
      (fun i => (U i).subtype) := by
  have hc := h.canonical l hl
  refine ⟨⟨h.prime,Elimination.count hc⟩,h,hc.congr ?_⟩
  intro i
  let d := explicitBasis (b i) (U i) (l i) (e i)
  let r := canonicalBasisRows (l i) (b i)
  have eq : (fun j => (U i).subtype (d.2 j)) = r.get := by
    funext j
    exact rowsBasis_apply r ((canonical_correct _ _).2.1.trans (e i))
      (canonical_correct _ _).2.2 j
  rw [columns_eq,eq]
  exact congrArg (matrix (b i)) (List.map_get_finRange r).symm

end Shown

namespace Map

variable {T : ∀ i, V i →ₗ[ZMod (p i)] W i} (h : Map Γ b c T)

theorem of_rows (s : Shown Γ b) (t : Shown Γ c)
    (hr : Word Γ (fun i => matrix (c i) ((List.finRange (n i)).map fun j => T i (b i j)))) :
    Map Γ b c T :=
  ⟨s,t,hr.congr fun _ => (columns_eq _ _ _).symm⟩

include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Map Δ (fun i => b (e i)) (fun i => c (e i)) (fun i => T (e i)) :=
  ⟨h.source.weaken f,h.target.weaken f,h.images.weaken f⟩

theorem liftFin (k : α → ℕ) :
    Map (Γ.bindFin k) (fun z => b z.1) (fun z => c z.1) (fun z => T z.1) :=
  ⟨h.source.liftFin k,h.target.liftFin k,h.images.liftFin k⟩

theorem apply (x : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => vector (c i) (T i (x i))) :=
  Nonunit.push T (fun i => axes (c i)) b h.source.prime h.target.width h.source.size
    h.images x hx

theorem atBasis (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (c i) (T i (b i (j i)))) :=
  h.apply _ (h.source.entry j hj)

theorem back (hi : ∀ i, Function.Injective (T i))
    (x : ∀ i, V i) (hx : Word Γ (fun i => vector (c i) (T i (x i)))) :
    Word Γ (fun i => vector (b i) (x i)) :=
  Nonunit.pull T (fun i => axes (c i)) b h.source.prime h.target.width h.source.size
    h.images hi x hx

end Map

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
