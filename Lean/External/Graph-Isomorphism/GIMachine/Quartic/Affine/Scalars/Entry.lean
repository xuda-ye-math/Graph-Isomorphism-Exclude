module

public import GIMachine.Quartic.Affine.Scalars.Coordinates
public import GIMachine.Quartic.Affine.Scalars.Basis
public import GIMachine.Quartic.Affine.Operators.Full

@[expose] public section

/-!
# Entries of a native operator in the computed basis

The input operator is supplied on the original generators, over the
prime field. Its native matrix is read by first evaluating the requested
column, then extracting one block in the tower basis.
-/

noncomputable section

namespace GI.RAM.Quartic.ScalarChart

open Module GI.FiniteAlgebra Formula Elimination

variable {α : Type} {Γ : Context α} {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {a : ∀ i, Coordinates (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    (h : ScalarChart Γ b a c)

include h

omit [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)] in
theorem vector {r : ∀ i, Fin (n i)} (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => row (a i).tests (c i (r i))) := by
  let t : ∀ i, Fin (Coordinates.fromBasis (c i)).gens.length :=
    fun i => ⟨(r i).val,by simp [Coordinates.fromBasis]⟩
  apply (row_at h.space.width h.vectors (i := t) hr).congr
  intro i
  simp [t,Coordinates.fromBasis]

set_option maxHeartbeats 510000 in
theorem matrix_entry [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
    (ha : Word Γ (fun i => rows (a i).tests (a i).gens))
    {T : ∀ i, End (K i) (V i)}
    (ht : Word Γ (fun i => row (a i).endomorphisms.tests ((T i).restrictScalars (ZMod (p i)))))
    {r s : ∀ i, Fin (n i)} (hr : Num Γ (fun i => (r i).val))
    (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests
      ((LinearMap.toMatrixAlgEquiv (c i) (T i)) (r i) (s i))) := by
  have hv := Operators.Full.apply_op (p := p) (V := V) a (fun i => (T i).restrictScalars (ZMod (p i)))
    h.space.field.prime h.space.width ha ht (fun i => c i (s i)) (h.vector (r := s) hs)
  apply (h.coefficient (v := fun i => T i (c i (s i))) hv (r := r) hr).congr
  intro i
  rw [LinearMap.toMatrixAlgEquiv_apply]

end GI.RAM.Quartic.ScalarChart

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra

theorem nativeChart {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (C : ∀ a, (M a).Chief) :
    ScalarChart Γ (fun a => (C a).scalarBasis) (fun a => (M a).coords)
      (fun a => ExtensionRows.basis (M a).powerBase.K (M a).coords) :=
  ⟨h.nativeSpace C,h.nativeBasis C⟩

end GI.RAM.First.Quartic.Inflation.Affine.Data
