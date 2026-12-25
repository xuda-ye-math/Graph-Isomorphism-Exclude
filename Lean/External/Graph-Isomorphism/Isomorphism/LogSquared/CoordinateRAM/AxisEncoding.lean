module

public import GIReduce.LogSquared.Coordinates.AxisTests
public import Isomorphism.LogSquared.CoordinateRAM.RankTable
public import Isomorphism.Enumeration.Chief.Rows.Factors

@[expose] public section

/-! # Use table order as a separating set of prime-field probes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine

variable (hc : Nonunit.Visible Γ c) (hn : Num Γ n)

theorem matrix_encoding {p k n : ℕ} [Fact p.Prime] {E W : Type}
    [Field E] [Algebra (ZMod p) E] [AddCommGroup W] [Module E W]
    [Module (ZMod p) W] [IsScalarTower (ZMod p) E W]
    (c : Basis (Fin k) (ZMod p) E) (b : Basis (Fin n) E W)
    (l : Coordinates (ZMod p) (End E W)) (A : End E W) :
    row (matrixTests c b l).tests A =
      Spectral.encode c (List.finRange n) (LinearMap.toMatrixAlgEquiv b A) := by
  simp only [Elimination.row,Elimination.values,matrixTests,List.map_map,Spectral.encode,Coeff.vector]
  rfl

include hc hn in
theorem unitTable (r s : ∀ i, Fin (n i))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Spectral.Table Γ c (fun i => List.finRange (n i))
      (fun i => LinearMap.toMatrixAlgEquiv (b i) (axisUnit (b i) (r i) (s i))) := by
  apply Spectral.Table.make hc (hn.congr fun _ => List.length_finRange.symm)
  intro β Δ e u x y hx hy
  have p := hc.weaken u
  apply (Word.iteEq (Spectral.At.fin hx) (hr.weaken u)
    (Word.iteEq (Spectral.At.fin hy) (hs.weaken u) p.one p.zero) p.zero).congr
  intro z
  rw [cell_unit]
  simp only [Fin.val_inj]
  split_ifs <;> first | rfl | tauto

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
