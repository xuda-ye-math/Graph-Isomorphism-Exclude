module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionCell

@[expose] public section

/-! # Read a tensor of arbitrary endomorphisms in row-major order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace OldTape
open Module GI.RAM.Quartic GI.FiniteAlgebra GI.RAM.Quartic.Elimination
open GI.LogSquared.Coordinates.Native
open scoped TensorProduct
variable {p k n : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n)

theorem squareCell {F U : Type} [Field F] [AddCommGroup U] [Module F U]
    {m : ℕ} (d : Basis (Fin m) F U) (A B : End F U) (i j : Fin (m*m)) :
    LinearMap.toMatrixAlgEquiv (TensorIndex.square d) (TensorProduct.map A B) i j =
      LinearMap.toMatrixAlgEquiv d A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      LinearMap.toMatrixAlgEquiv d B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨w,x⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp only [LinearMap.toMatrixAlgEquiv_apply,TensorIndex.pair,
    TensorProduct.map_tmul,Equiv.symm_apply_apply]
  rw [TensorIndex.square,Basis.repr_reindex_apply,Equiv.symm_apply_apply,Basis.tensorProduct_repr_tmul_apply]
  simp [mul_comm]

abbrev Table (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i)) (A : ∀ i, End (K i) (V i)) :=
  Spectral.Table Γ c (fun i => List.finRange (n i))
    (fun i => LinearMap.toMatrixAlgEquiv (b i) (A i))

include hc hn in
theorem squareTable {A B : ∀ i, End (K i) (V i)} (ha : Table Γ c b A) (hb : Table Γ c b B) :
    Table Γ c (fun i => TensorIndex.square (b i)) (fun i => TensorProduct.map (A i) (B i)) := by
  apply Spectral.Table.make hc ((hn.mul hn).congr fun _ => List.length_finRange.symm)
  intro β Δ e inc r s hr hs
  have t := hc.weaken inc
  have h := hn.weaken inc
  have len := h.congr fun _ => List.length_finRange.symm
  obtain ⟨ru,rv⟩ := TensorPlay.halves h r (Spectral.At.fin hr)
  obtain ⟨su,sv⟩ := TensorPlay.halves h s (Spectral.At.fin hs)
  have x := Spectral.Table.entry (A := fun i => LinearMap.toMatrixAlgEquiv (b (e i)) (A (e i)))
    (ha.weaken inc) t len
    (Spectral.At.ofFin ru) (Spectral.At.ofFin su)
  have y := Spectral.Table.entry (A := fun i => LinearMap.toMatrixAlgEquiv (b (e i)) (B (e i)))
    (hb.weaken inc) t len
    (Spectral.At.ofFin rv) (Spectral.At.ofFin sv)
  exact (t.mul _ _ x y).congr fun i =>
    congrArg (row (Coordinates.fromBasis (c (e i))).tests) (squareCell _ _ _ _ _).symm

end OldTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
