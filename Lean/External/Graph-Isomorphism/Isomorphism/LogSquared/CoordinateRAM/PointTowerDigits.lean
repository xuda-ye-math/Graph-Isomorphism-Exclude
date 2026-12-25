module

public import GIMachine.Quartic.Affine.Scalars.Coordinates
public import GIMachine.Quartic.Affine.Nonunit.Visible
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-! # Read and pack scalar blocks of a rectangular extension-field tower -/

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

theorem splitIndex (hk : Num Γ k) (j : ∀ i, Fin (n i * k i))
    (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (finProdFinEquiv.symm (j i)).1.val) ∧
      Num Γ (fun i => (finProdFinEquiv.symm (j i)).2.val) := by
  have d := First.Atom.Prime.divide hj hk
  exact ⟨d,(hj.sub (hk.mul d)).congr fun _ => Nat.mod_eq_sub_mul_div.symm⟩

theorem extract (hk : Num Γ k) (v : ∀ i, V i)
    (hv : Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).tests (v i)))
    (r : ∀ i, Fin (n i)) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests ((c i).repr (v i) (r i))) := by
  apply pack_residues b _ hk
  let j := fun z : Σ i, Fin (k i) => finProdFinEquiv (r z.1,z.2)
  have hj : Num (Γ.bindFin k) (fun z => (j z).val) :=
    (Num.finIndex Γ k).add ((hk.liftFin k).mul (hr.liftFin k))
  have q := basis_residue (p := fun z : Σ i, Fin (k i) => p z.1)
    (c := fun z => tower (b z.1) (c z.1)) (v := fun z => v z.1)
    (hv.liftFin k) (r := j) hj
  exact q.congr fun z => tower_repr (b z.1) (c z.1) (v z.1) (r z.1) z.2

end TowerReduction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
