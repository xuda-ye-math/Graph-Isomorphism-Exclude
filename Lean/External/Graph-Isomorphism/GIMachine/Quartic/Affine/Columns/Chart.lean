module

public import GIMachine.Quartic.Affine.Columns.Probes

@[expose] public section

/-!
# An ordered native basis from a displayed generating list

Keep a column when it lies outside the span of the columns strictly
to its right. Only the tests are expanded into prime-field coordinates.
The candidate columns are the original generators over the native field.
-/

noncomputable section

namespace GI.RAM.Quartic.Columns

open Formula Module GI.FiniteAlgebra Elimination Spectral

variable {α : Type} {Γ : Context α}
    {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (K i) (W i)]
    [∀ i, Module (ZMod (p i)) (W i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (W i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {a : ∀ i, Coordinates (K i) (W i)}

theorem space (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (a i).tests.length)) :
    ScalarSpace Γ b (fun i => restrict (b i) (a i)) := by
  refine ⟨v,(n.mul v.width).congr (fun i =>
    (Transport.expanded_lengths (Coordinates.fromBasis (b i)) (a i)).2.symm),?_⟩
  intro β Δ e inc c w hc hw
  apply write (a := fun z => a (e z)) (v.weaken inc) (n.weaken inc)
  intro γ Θ f nxt r hr
  have vf := (v.weaken inc).weaken nxt
  have hg := read (a := fun u => a (e (f u))) vf
    (w := fun u => w (f u)) (hw.weaken nxt) hr
  apply (vf.mul (fun u => c (f u)) (fun u => r u (w (f u))) (hc.weaken nxt) hg).congr
  intro u
  rw [map_smul,smul_eq_mul]

theorem chart (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (a i).tests.length))
    (g : Word Γ (fun i => rows (restrict (b i) (a i)).tests (a i).gens)) :
    ScalarChart Γ b (fun i => restrict (b i) (a i))
      (fun i => ExtensionRows.basis (K i) (a i)) := by
  have s := space (a := a) v n
  refine ⟨s,?_⟩
  apply (s.select (xs := fun i => (a i).gens) g).congr
  intro i
  rw [ExtensionRows.basis_gens]

end GI.RAM.Quartic.Columns
