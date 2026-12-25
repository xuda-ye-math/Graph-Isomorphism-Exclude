module

public import GIMachine.Quartic.Affine.Columns.Chart
public import GIReduce.Algebra.Finite.SplitColumns

@[expose] public section

/-!
# Recovering the ordered quotient basis from one ambient matrix

The matrix and the ambient order completely specify the measured
columns. The actual quotient and the section occur only in the proof.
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
    {U R : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (K i) (U i)]
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (C : ∀ i, SplitColumns (K i) (U i) (W i) (R i))
    (v : Nonunit.Visible Γ b)
    (n : Num Γ (fun i => (C i).order.length))

theorem untest {Z : α → Type} {rs : ∀ i, List (Z i)}
    (f : ∀ i, Z i → W i →ₗ[K i] K i) {g : ∀ i, W i →ₗ[K i] K i}
    (h : At Γ (fun i => (rs i).map (f i)) g) :
    ∃ r : ∀ i, Z i, At Γ rs r ∧ ∀ i, g i = f i (r i) := by
  obtain ⟨j,hj,ej⟩ := h
  let k := fun i => Fin.cast (List.length_map ..) (j i)
  refine ⟨fun i => (rs i).get (k i),⟨k,hj,fun _ => rfl⟩,fun i => ?_⟩
  rw [← ej i]
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
include n in
theorem width : Num Γ (fun i => (C i).coords.tests.length) :=
  n.congr fun _ => (List.length_map ..).symm

include v n

theorem column
    (h : Spectral.Table Γ b (fun i => (C i).order)
      (fun i => LinearMap.toMatrixAlgEquiv (C i).basis (C i).block))
    {s : ∀ i, R i} (hs : At Γ (fun i => (C i).order) s) :
    Word Γ (fun i => row (restrict (b i) (C i).coords).tests ((C i).image (s i))) := by
  apply write (a := fun i => (C i).coords) v (width C n)
  intro β Δ e inc g hg
  obtain ⟨r,hr,er⟩ := untest (rs := fun z => (C (e z)).order)
    (fun z => (C (e z)).test) hg
  apply (Spectral.Table.entry (A := fun z => LinearMap.toMatrixAlgEquiv
    (C (e z)).basis (C (e z)).block) (h.weaken inc) (v.weaken inc)
    (n.weaken inc) hr (hs.weaken inc)).congr
  intro z
  rw [er z,SplitColumns.entry]

theorem quotient
    (h : Spectral.Table Γ b (fun i => (C i).order)
      (fun i => LinearMap.toMatrixAlgEquiv (C i).basis (C i).block)) :
    ScalarChart Γ b (fun i => restrict (b i) (C i).coords)
      (fun i => (C i).quotientBasis) := by
  apply chart (a := fun i => (C i).coords) v (width C n)
  let m := fun i => (C i).order.length
  apply map_rows (cs := fun i => (restrict (b i) (C i).coords).tests)
    (l := fun i => (C i).order) (fun i => (C i).image) n
  exact column (Γ := Γ.bindFin m) (fun z => C z.1) (v.liftFin m) (n.liftFin m)
    (h.liftFin m) ⟨Sigma.snd,Num.finIndex Γ m,fun _ => rfl⟩

end GI.RAM.Quartic.Columns
