module

public import Isomorphism.LogSquared.CoordinateRAM.Reversible

@[expose] public section

/-! # Compute each corrected translation using two exact commutators -/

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
variable {s t : ∀ i, List (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.Orthogonal
variable {F W G : α → Type} [∀ i, Field (F i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module (F i) (W i)] [∀ i, Group (G i)]
    {Q : ∀ i, QuadraticForm (F i) (W i)}
    (ρ : ∀ i, ProjectiveRight (K i) (G i) (Dual (K i) (V i)))
    (H : ∀ i, Polar.Heads (Q i) (G i)) (P : ∀ i, Plane (Q i))
    (C : ∀ i, GI.LogSquared.Classical.Polar.Chart (P i))

theorem polarMotion (v : ∀ i, W i)
    (hg : Reversible Γ c b (fun i => (ρ i).act (H i).g⁻¹))
    (hx : Reversible Γ c b (fun i => (ρ i).act ((H i).X (v i))⁻¹))
    (hu : Reversible Γ c b (fun i => (ρ i).act ((H i).X (P i).u)⁻¹))
    (hy : Reversible Γ c b (fun i => (ρ i).act ((H i).Y ((-Q i (v i)) • (P i).v))⁻¹)) :
    Reversible Γ c b (fun i => Polar.operators (ρ i) (H i) (P i) (C i)
      (Multiplicative.ofAdd (v i))) :=
  (hg.commutator hx).mul (hu.commutator hy)

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
