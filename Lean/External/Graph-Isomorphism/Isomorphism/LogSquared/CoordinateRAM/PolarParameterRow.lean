module

public import Isomorphism.LogSquared.CoordinateRAM.PolarParameters

@[expose] public section

/-! # Run any readable test on the filtered parameter pairs in list order -/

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

open GI.LogSquared.Wide.Wire.ModelPlay PolarPlay
variable {B : α → Format}

theorem parameterRow (h : Supply Γ B)
    (f : ∀ i, (B i).K × (B i).K → Module.End (K i) (Dual (K i) (V i)))
    (read : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ r : ∀ z, (B (e z)).K × (B (e z)).K,
        ModelPlay.Scalar Δ (fun z => B (e z)) (fun z => (r z).1) →
        ModelPlay.Scalar Δ (fun z => B (e z)) (fun z => (r z).2) →
          Operates Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => f (e z) (r z))) :
    PolarRow Γ c b (fun i => (parameters (B i)).map (f i)) := by
  obtain ⟨u,v⟩ := parameterLists h
  refine ⟨u.count.congr fun _ => (List.length_map _).symm,?_⟩
  intro β Δ e t j hj
  let r := fun z => (j z).cast (List.length_map _)
  let a := fun z => (parameters (B (e z))).get (r z)
  have eq (z) :  ((parameters (B (e z))).map (f (e z))).get (j z) =
      f (e z) (a z) := by
    simp [a,r]
  simp only [eq]
  intro γ Θ d o y hy δ Ξ l g k hk
  exact read e t a ((u.pull e t.port t.value).get r hj)
    ((v.pull e t.port t.value).get r hj) d o y (@hy) l g k hk

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
