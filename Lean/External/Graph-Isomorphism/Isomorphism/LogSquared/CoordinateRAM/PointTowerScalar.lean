module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerPack

@[expose] public section

/-! # Compute scalar multiplication and native unit columns directly on the tower -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
namespace TowerReduction

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))
open GI.RAM.Quartic.Elimination

variable (h : Nonunit.Visible Γ b) (hn : Num Γ n)
include h hn

theorem smul (f : ∀ i, K i) (v : ∀ i, V i)
    (hf : Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (f i)))
    (hv : Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).tests (v i))) :
    Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).tests (f i • v i)) := by
  apply assemble c h.size hn
  intro β Δ e inc r hr
  have q := extract (fun i => c (e i)) (h.size.weaken inc) (fun i => v (e i))
    (hv.weaken inc) r hr
  apply (h.product inc (fun i => f (e i)) (fun i => (c (e i)).repr (v (e i)) (r i))
    (hf.weaken inc) q).congr
  intro i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem axis (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).tests (c i (j i))) := by
  apply assemble c h.size hn
  intro β Δ e inc r hr
  apply (Word.iteEq (hj.weaken inc) hr (h.one.weaken inc) (h.zero.weaken inc)).congr
  intro i
  simp only [Basis.repr_self,Finsupp.single_apply,Fin.ext_iff]
  split <;> rfl

end TowerReduction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
