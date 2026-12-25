module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerDigits
public import Isomorphism.LogSquared.CoordinateRAM.AxisEncoding

@[expose] public section

/-! # Reading a rank-one matrix in a displayed field basis -/

noncomputable section
namespace GIE.Directions

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.Quartic.Elimination
open GI.LogSquared.Wide.Wire.CoordinatePlay GI.FiniteAlgebra Module
open GI.LogSquared.Coordinates.Native GI.LogSquared.Coordinates.Native.TensorIndex
open scoped Classical
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {f : ∀ i, Dual (K i) (V i)}

theorem entries (hc : Nonunit.Visible Γ c)
    (hf : Word Γ (fun i => row (Coordinates.fromBasis
      (ExtensionRows.tower (c i) (b i).dualBasis)).tests (f i))) :
    TensorPlay.Entries Γ c b f := by
  intro β Δ e u j hj
  exact (TowerReduction.extract (fun i => (b (e i)).dualBasis) (b := fun i => c (e i))
    (hc.size.weaken u) (fun i => f (e i)) (hf.weaken u) j hj).congr fun i =>
    congrArg (row (Coordinates.fromBasis (c (e i))).tests) ((b (e i)).dualBasis_repr _ _)

theorem matrix (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (hf : TensorPlay.Entries Γ c b f)
    (r : ∀ i, Fin (n i)) (hr : Num Γ (fun i => (r i).val)) :
    Spectral.Table Γ c (fun i => List.finRange (n i))
      (fun i => LinearMap.toMatrixAlgEquiv (b i) ((f i).smulRight (b i (r i)))) := by
  apply Spectral.Table.make hc (hn.congr fun _ => List.length_finRange.symm)
  intro β Δ e u x y hx hy
  have hw := hf e u y (Spectral.At.fin hy)
  apply (Word.iteEq (Spectral.At.fin hx) (hr.weaken u) hw (hc.weaken u).zero).congr
  intro z
  rw [LinearMap.toMatrixAlgEquiv_apply,LinearMap.smulRight_apply,
    map_smul,Basis.repr_self,Finsupp.smul_apply,Finsupp.single_apply]
  by_cases h : r (e z) = x z
  · rw [ite_eq_left h,ite_eq_left (congrArg Fin.val h.symm),smul_eq_mul,mul_one]
  · rw [ite_eq_right h,ite_eq_right (mt Fin.ext (Ne.symm h)),smul_zero]

end GIE.Directions
