module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Implement
public import Isomorphism.SingleExponential.Auxiliary.Basis.Maps
public import GIMachine.Quartic.Affine.Nonunit.Witness
public import GIMachine.Quartic.Affine.Operators.Flat

@[expose] public section

/-!
# Reading the implementing unit on the word machine

The matrix of differences has one row for each unknown basis
coefficient. Each row concatenates the coordinates of the differences
over the ordered basis. A successful scan has a one-bit option tag.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open Module GI.FiniteAlgebra GI.RAM GI.RAM.Quartic
open GI.RAM.Formula GI.RAM.Quartic.Elimination
open GI.RAM.Auxiliary.SingleExponential GI.RAM.Auxiliary.SingleExponential.BasisRAM

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    {f : ∀ i, A i ≃ₐ[ZMod (p i)] A i}

namespace Intertwining

variable (v : GI.RAM.Quartic.Nonunit.Visible Γ b)
    (hf : BasisRAM.Map Γ b b (fun i => (f i).toLinearMap))
include v hf

theorem differences (x : ∀ i, A i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => row (probes (axes (b i)) (f i)) (x i)) := by
  let xs := fun i => (axes (b i)).gens
  let cs := fun i => (axes (b i)).tests
  let k := fun i => (xs i).length
  let g := fun i (y : A i) (t : A i →ₗ[ZMod (p i)] ZMod (p i)) =>
    t (x i * y - f i y * x i)
  apply (Operators.flatten xs cs g v.width ?_).congr
  · intro i
    rw [row, values, probes, List.map_map]
    rfl
  apply Coeff.write_matrix v.height
  let y := fun z : Σ i, Fin (k i) => (xs z.1).get z.2
  have hy := all_rows (xs := xs) (cs := cs) v.width v.basis
  have hfy := (hf.liftFin k).apply y hy
  have w := v.liftFin k
  have l := w.mul (fun z => x z.1) y (hx.liftFin k) hy
  have r := w.mul (fun z => f z.1 (y z)) (fun z => x z.1) hfy (hx.liftFin k)
  exact sub_row w.prime l r

theorem first_word :
    Word Γ (fun i => result (axes (b i)).tests (first (axes (b i)) (f i))) := by
  let d := fun i => axes (b i)
  let cs := fun i => probes (d i) (f i)
  let ds := fun i => (d i).tests
  let xs := fun i => (d i).gens
  let k := fun i => (xs i).length
  have hc : Num Γ (fun i => (cs i).length) := (v.height.mul v.width).congr fun i => by
    simp only [cs, probes, List.length_map, List.length_product, d, axes]
  have hx : Word Γ (fun i => rows (cs i) (xs i)) := by
    have hv := all_rows (xs := xs) (cs := ds) v.width v.basis
    have hw := differences (f := fun z => f z.1) (v.liftFin k) (hf.liftFin k)
      (fun z => (xs z.1).get z.2) hv
    have hm := map_rows (I := A) (l := xs) (cs := cs) (fun _ => id) v.height hw
    exact hm.congr fun _ => by rw [List.map_id]
  exact GI.RAM.Quartic.Nonunit.witness d (fun i => solutions (d i) (f i)) v.width
    (kernel_with cs ds xs v.prime hc v.width hx v.basis)

end Intertwining

theorem implement_word [∀ i, IsSimpleRing (A i)]
    (h : ∀ i, ∃ u : (A i)ˣ, f i = Ideals.inner (ZMod (p i)) u)
    (v : GI.RAM.Quartic.Nonunit.Visible Γ b)
    (hf : BasisRAM.Map Γ b b (fun i => (f i).toLinearMap)) :
    Word Γ (fun i => vector (b i) (implement (b i) (f i) (h i)).val) := by
  apply ((Intertwining.first_word v hf).drop (Num.const Γ 1)).congr
  intro i
  rw [axes, implement_eq (b i) (f i) (h i)]
  rfl

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
