module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerDigits

@[expose] public section

/-! # Assemble a vector from readable native coefficients -/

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

theorem pair_repr {K V : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [AddCommGroup V] [Module (ZMod p) V] [Module K V] [IsScalarTower (ZMod p) K V]
    {n k : ℕ} (b : Basis (Fin k) (ZMod p) K) (c : Basis (Fin n) K V)
    (v : V) (i : Fin (n*k)) :
    b.repr (c.repr v (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 =
      (tower b c).repr v i := by
  rw [← tower_repr]
  exact congrArg ((tower b c).repr v) (finProdFinEquiv.apply_symm_apply i)

theorem assemble (hk : Num Γ k) (hn : Num Γ n) (v : ∀ i, V i)
    (h : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ r : ∀ j, Fin (n (e j)), Num Δ (fun j => (r j).val) →
        Word Δ (fun j => row (Coordinates.fromBasis (b (e j))).tests
          ((c (e j)).repr (v (e j)) (r j)))) :
    Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).tests (v i)) := by
  let m := fun i => n i * k i
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  obtain ⟨hr,hs⟩ := splitIndex (n := fun z : Σ i, Fin (m i) => n z.1) (hk.liftFin m)
    Sigma.snd (Num.finIndex Γ m)
  let t := fun z : Σ i, Fin (m i) => finProdFinEquiv.symm z.2
  let r := fun z => (t z).1
  have w := h inc r hr
  apply pack_residues (fun i => tower (b i) (c i)) v (hn.mul hk)
  exact (basis_residue (p := fun z : Σ i, Fin (m i) => p z.1) (c := fun z => b z.1)
    (v := fun z => (c z.1).repr (v z.1) (r z)) w (r := fun z => (t z).2) hs).congr
    fun z => pair_repr (b z.1) (c z.1) (v z.1) z.2

end TowerReduction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
