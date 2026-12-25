module

public import GIMachine.Quartic.Affine.Columns.Quotient
public import GIMachine.Quartic.Affine.Columns.Vector

@[expose] public section

/-!
# Passing between a measured quotient and its section

The list of probes of the quotient is obtained by restricting the
ambient coordinate probes to the section. Thus one can read either
description from the other without a separate matrix for the section.
-/

noncomputable section

namespace GI.RAM.Quartic.Columns

open Formula Module GI.FiniteAlgebra Elimination Spectral

theorem mapped {α : Type} {Γ : Context α} {X Y : α → Type}
    {xs : ∀ i, List (X i)} {x : ∀ i, X i}
    (f : ∀ i, X i → Y i) (h : At Γ xs x) :
    At Γ (fun i => (xs i).map (f i)) (fun i => f i (x i)) := by
  obtain ⟨j,hj,ej⟩ := h
  refine ⟨fun i => Fin.cast (List.length_map ..).symm (j i),hj,fun i => ?_⟩
  change _ = f i (x i)
  rw [← ej i]
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

variable {α : Type} {Γ : Context α}
    {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (K i) (W i)]
    [∀ i, Module (ZMod (p i)) (W i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (W i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {U R : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (K i) (U i)]
    (C : ∀ i, SplitColumns (K i) (U i) (W i) (R i))
    (v : Nonunit.Visible Γ b)
    (n : Num Γ (fun i => (C i).order.length))

include v

set_option maxHeartbeats 410000 in
theorem sectionVector {w : ∀ i, W i}
    (hw : Word Γ (fun i => row (restrict (b i) (C i).coords).tests (w i))) :
    Vector Γ b (fun i => (C i).basis) (fun i => (C i).order) (fun i => (C i).inc (w i)) := by
  intro β Δ e inc r hr
  exact read (a := fun z => (C (e z)).coords) (v.weaken inc) (w := fun z => w (e z))
    (hw.weaken inc) (r := fun z => (C (e z)).test (r z))
    (mapped (X := fun z => R (e z)) (Y := fun z => W (e z) →ₗ[K (e z)] K (e z))
      (xs := fun z => (C (e z)).order) (fun z => (C (e z)).test) hr)

include n

theorem sectionRow {w : ∀ i, W i}
    (hw : Vector Γ b (fun i => (C i).basis) (fun i => (C i).order)
      (fun i => (C i).inc (w i))) :
    Word Γ (fun i => row (restrict (b i) (C i).coords).tests (w i)) := by
  apply write (a := fun i => (C i).coords) v (width C n)
  intro β Δ e inc g hg
  obtain ⟨r,hr,er⟩ := untest (rs := fun z => (C (e z)).order)
    (fun z => (C (e z)).test) hg
  apply (hw inc r hr).congr
  intro z
  rw [er z]
  rfl

end GI.RAM.Quartic.Columns
