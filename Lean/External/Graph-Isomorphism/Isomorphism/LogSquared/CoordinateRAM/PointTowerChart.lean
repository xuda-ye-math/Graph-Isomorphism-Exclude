module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerCanonical

@[expose] public section

/-! # Use the flattened extension coordinates as the scalar chart itself -/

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
    {a : ∀ i, Coordinates (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    (h : ScalarChart Γ b a c)

include h

omit [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)] in
theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    ScalarChart Δ (fun i => b (e i)) (fun i => a (e i)) (fun i => c (e i)) :=
  ⟨h.space.weaken inc,h.vectors.weaken inc⟩

theorem flatten :
    ScalarChart Γ b (fun i => Coordinates.fromBasis (tower (b i) (c i))) c := by
  refine ⟨⟨h.space.field,Nonunit.basis_width _ (h.size.mul h.space.field.size),?_⟩,
    encodeList h h.vectors⟩
  intro β Δ e inc f v hf hv
  have d := weaken h inc
  exact d.encode (v := fun i => f i • v i)
    (h.space.act inc f v hf (d.decode (v := v) hv))

end TowerReduction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
