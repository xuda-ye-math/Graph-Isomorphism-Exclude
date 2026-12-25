module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionTransport

@[expose] public section

/-! # Build the whole change of basis from images of extension basis vectors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

open GI.FiniteAlgebra.ExtensionRows
variable {n : α → ℕ} {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))

variable {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (V i))

def Images (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ j : ∀ i, Fin (n (u i)), Num Δ (fun i => (j i).val) →
    Word Δ (fun i => JobTape.restrictedRow (b (u i)) (d (u i)) (c (u i) (j i)))

theorem ofImages (h : Nonunit.Visible Γ b) (hn : Num Γ n) (hm : Num Γ m)
    (hi : Images c d Γ b) : Change c d Γ b := by
  let _ : ∀ i, Module (ZMod (p i)) (V i) :=
    fun i => Module.compHom _ (algebraMap (ZMod (p i)) (K i))
  let _ : ∀ i, IsScalarTower (ZMod (p i)) (K i) (V i) :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l := fun i => List.finRange (n i * k i)
  let t := fun i => (l i).length
  have ht : Num Γ t := (hn.mul h.size).congr fun _ => List.length_finRange.symm
  let j := fun z : Σ i, Fin (t i) => (l z.1).get z.2
  have hj : Num (Γ.bindFin t) (fun z => (j z).val) :=
    (Num.finIndex Γ t).congr fun z => by simp [j,l]
  let r := fun z => finProdFinEquiv.symm (j z)
  obtain ⟨hr,hs⟩ := TowerReduction.splitIndex (n := fun z : Σ i, Fin (t i) => n z.1)
    (h.size.liftFin t) j hj
  have inc : Inclusion Γ (Γ.bindFin t) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hv := hi inc (fun z => (r z).1) hr
  have ha := Nonunit.basis_row (fun z => b z.1) (fun z => (r z).2)
    (h.prime.liftFin t) (h.size.liftFin t) hs
  have hw := TowerReduction.smul (fun z => d z.1) (h.liftFin t) (hm.liftFin t)
    (fun z => b z.1 (r z).2) (fun z => c z.1 (r z).1) ha hv
  apply map_rows (l := l) (p := p) (V := V)
    (cs := fun i => (Coordinates.fromBasis (tower (b i) (d i))).tests)
    (fun i => tower (b i) (c i)) ht
  apply hw.congr
  intro z
  rw [← tower_apply,Prod.mk.eta]
  simp only [r,Equiv.apply_symm_apply]
  rfl

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
