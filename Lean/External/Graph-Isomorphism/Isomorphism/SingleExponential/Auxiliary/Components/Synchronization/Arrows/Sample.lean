module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Span

@[expose] public section

/-!
# Displaying the commutant search

The scalar and operator bases come from the canonical subspace bases of
the ambient corner. Compute all field scalars inside the commutant through
its embedding, and run the small-orbit search against the scalar subspace.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation BasisRAM

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {C : α → Type} [∀ i, Ring (C i)] [∀ i, Algebra (ZMod (p i)) (C i)] [∀ i, IsSimpleRing (C i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (C i)}
    {E : ∀ i, Subalgebra (ZMod (p i)) (C i)}
    (h : Nonunit.Visible Γ b)
    (op : Subbasis Γ b (fun i => (operators (E i)).toSubmodule))

include h op in
theorem scalarImages :
    Word Γ (fun i => matrix (opBasis (b i) (E i)).2
      (Escape.scalarRows (F := Subalgebra.center (ZMod (p i)) (C i)) (K := ZMod (p i)) (scalarBasis (b i)).2 (operators (E i)))) := by
  have hs := CommonRAM.rows (Subfields.centerSubbasis h)
  refine op.pullRows (fun _ => Subtype.val_injective) _ (hs.congr fun i => ?_)
  rw [Escape.scalarRows, List.map_map]
  simp only [Coordinates.fromBasis, Common.rows, List.map_map, Function.comp_def]
  rfl

variable [∀ i, Finite (C i)]
    [∀ i, IsSemisimpleRing (E i)]
    {H X : α → Type} [∀ i, Group (H i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {d : ∀ i, Tables.Subset.Domain (X i)} {π : ∀ i, H i →* Equiv.Perm (X i)}
    {a : ∀ i, H i →* operators (E i) ≃ₐ[Subalgebra.center (ZMod (p i)) (C i)] operators (E i)}
    {l : ∀ i, List (H i)}
    (lin : ∀ i, Subalgebra.center (ZMod (p i)) (C i) ≤ E i)
    (proper : ∀ i, E i ≠ ⊤)
    (u : EscapeRAM.Input Γ d π a l (fun i => (opBasis (b i) (E i)).2))

include h op in
theorem sampleDisplay :
    Word Γ (fun i => vector (opBasis (b i) (E i)).2
      (sample (b i) (E i) (lin i) (proper i) (d i) (π i) (u.faithful i) (a i))) := by
  have : ∀ i, Finite (operators (E i)) := fun i => finite_operators (E i)
  have : ∀ i, IsSemisimpleRing (operators (E i)) :=
    fun i => (operator_properties (E i) (lin i) (proper i)).1
  let _ : ∀ i, Fintype (Label (operators (E i))) := fun _ => Fintype.ofFinite _
  have hx := scalarImages h op
  refine u.choose (fun i => (scalarBasis (b i)).2) hx
    (fun i => (⊥ : Subalgebra (Subalgebra.center (ZMod (p i)) (C i)) (C i)).comap (embed (E i)))
    _ (fun i => ?_) hx (fun i => Escape.proper (embed (E i)) ⊥
      (operator_properties (E i) (lin i) (proper i)).2)
  rw [Escape.scalar_span]
  ext x
  let K := Subalgebra.center (ZMod (p i)) (C i)
  change x ∈ Submodule.span K ({1} : Set (operators (E i))) ↔
    embed (E i) x ∈ (⊥ : Subalgebra K (C i))
  rw [Submodule.mem_span_singleton, Algebra.mem_bot]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, by rw [Algebra.smul_def, mul_one, AlgHom.commutes]⟩
  · rintro ⟨r, he⟩
    refine ⟨r, ?_⟩
    rw [Algebra.smul_def, mul_one]
    exact Subtype.ext he

include h op in
theorem smallTests :
    Subbasis Γ (fun i => (opBasis (b i) (E i)).2)
      (fun i => (Escape.test (a i)
        (sample (b i) (E i) (lin i) (proper i) (d i) (π i) (u.faithful i) (a i))).restrictScalars
          (ZMod (p i))) := by
  let z := fun i => sample (b i) (E i) (lin i) (proper i) (d i) (π i) (u.faithful i) (a i)
  let k := fun i => (scalarBasis (b i)).2
  let c := fun i => (opBasis (b i) (E i)).2
  have hs := scalarImages h op
  have hx := u.orbitMatrix k hs z (sampleDisplay h op lin proper u)
  exact reduced u.space _ (fun i => Escape.testRows (k i) (c i) (a i) (z i) (l i))
    (fun i => Escape.test_span (k i) (c i) (a i) (z i) (l i) (u.top i))
    (Elimination.append_rows hx hs)

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
