module

public import Isomorphism.LogSquared.LightRAM.Orbit

@[expose] public section

/-! # Write the scalar-major basis used by the prime auxiliary solver -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
open GI.LogSquared.Wide.Wire.CoordinatePlay
namespace FieldFirst

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))
open GI.RAM.Quartic.Elimination

abbrev major {K V : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [AddCommGroup V] [Module (ZMod p) V] [Module K V] [IsScalarTower (ZMod p) K V]
    {n k : ℕ} (b : Basis (Fin k) (ZMod p) K) (c : Basis (Fin n) K V) :=
  (b.smulTower c).reindex finProdFinEquiv

theorem assemble (hk : Num Γ k) (hn : Num Γ n) (v : ∀ i, V i)
    (h : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ r : ∀ j, Fin (n (e j)), Num Δ (fun j => (r j).val) →
        Word Δ (fun j => Elimination.row (Coordinates.fromBasis (b (e j))).tests
          ((c (e j)).repr (v (e j)) (r j)))) :
    Word Γ (fun i => Elimination.row (Coordinates.fromBasis (major (b i) (c i))).tests (v i)) := by
  let m := fun i => k i * n i
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  obtain ⟨hs,hr⟩ := TowerReduction.splitIndex (n := fun z : Σ i, Fin (m i) => k z.1)
    (hn.liftFin m) Sigma.snd (Num.finIndex Γ m)
  let t := fun z : Σ i, Fin (m i) => finProdFinEquiv.symm z.2
  let r := fun z => (t z).2
  have w := h inc r hr
  apply pack_residues (fun i => major (b i) (c i)) v (hk.mul hn)
  apply (basis_residue (p := fun z : Σ i, Fin (m i) => p z.1) (c := fun z => b z.1)
    (v := fun z => (c z.1).repr (v z.1) (r z)) w (r := fun z => (t z).1) hs).congr
  intro z
  rw [major,Basis.repr_reindex_apply,Basis.smulTower_repr]

end FieldFirst

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
