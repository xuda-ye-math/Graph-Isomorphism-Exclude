module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackRender
public import Isomorphism.LogSquared.CoordinateRAM.PointTowerScalar

@[expose] public section

/-! # Construct the full tower chart from the field arithmetic and ambient dimension -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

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

theorem direct (h : Nonunit.Visible Γ b) (hn : Num Γ n) :
    ScalarChart Γ b (fun i => Coordinates.fromBasis (tower (b i) (c i))) c := by
  refine ⟨⟨h,Nonunit.basis_width _ (hn.mul h.size),?_⟩,?_⟩
  · intro β Δ e inc f v hf hv
    exact smul (fun i => c (e i)) (h.weaken inc) (hn.weaken inc) f v hf hv
  · let l := fun i => List.finRange (n i)
    let m := fun i => (l i).length
    have lm : Num Γ m := hn.congr fun _ => List.length_finRange.symm
    let j := fun z : Σ i, Fin (m i) => (l z.1).get z.2
    have hj : Num (Γ.bindFin m) (fun z => (j z).val) :=
      (Num.finIndex Γ m).congr fun z => by simp [j,l]
    have w := axis (fun z => c z.1) (h.liftFin m) (hn.liftFin m) j hj
    exact map_rows (l := l) (p := p) (V := V)
      (cs := fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests)
      (fun i => c i) lm w

end TowerReduction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
