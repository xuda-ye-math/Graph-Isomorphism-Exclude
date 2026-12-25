module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionApply

@[expose] public section

/-! # Restrict the scalar action only after computing extension coefficients -/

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

theorem linear (T : ∀ i, V i →ₗ[K i] V i)
    (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (a : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ r : ∀ i, Fin (n (e i)), Num Δ (fun i => (r i).val) →
      ∀ s : ∀ i, Fin (n (e i)), Num Δ (fun i => (s i).val) →
      Word Δ (fun i => row (Coordinates.fromBasis (b (e i))).tests
        ((c (e i)).repr (T (e i) (c (e i) (s i))) (r i))))
    (v : ∀ i, V i) (hv : Word Γ (fun i => JobTape.restrictedRow (b i) (c i) (v i))) :
    Word Γ (fun i => JobTape.restrictedRow (b i) (c i) (T i (v i))) := by
  let _ : ∀ i, Module (ZMod (p i)) (V i) :=
    fun i => Module.compHom _ (algebraMap (ZMod (p i)) (K i))
  let _ : ∀ i, IsScalarTower (ZMod (p i)) (K i) (V i) :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact applyMap c c T h hn hn a v hv

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
