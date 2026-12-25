module

public import Isomorphism.LogSquared.CoordinateRAM.IndexedOutput

@[expose] public section

/-! # Transport indexed cover actions and inverse quotient actions to tensor squares -/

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

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.Faithful (Perm)
variable {H G J : α → Type} [∀ i, Group (H i)] [∀ i, Group (G i)] [∀ i, Group (J i)]
    {table : ∀ i, List (H i)} {ρ : ∀ i, H i →* (V i ≃ₗ[K i] V i)}
    {m : α → ℕ} {π : ∀ i, G i →* J i} {u : ∀ i, G i →* Perm (m i)}
    {Q : ∀ i, ProjectiveRight (K i) (J i) (V i)}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
include hc hn

theorem squareTable (w : TableAction Γ c b table ρ) :
    TableAction Γ c (fun i => GI.LogSquared.Coordinates.Native.TensorIndex.square (b i)) table (fun i => squareAction (ρ i)) := by
  intro β Δ e t j hj r s hr hs
  exact tensor (b := fun z => b (e z))
    (a := fun z => ρ (e z) ((table (e z)).get (j z)))
    (hc.weaken t) (hn.weaken t) (w e t j hj) r s hr hs

theorem squareInverse (w : InverseTable Γ c b π u Q) :
    InverseTable Γ c (fun i => GI.LogSquared.Coordinates.Native.TensorIndex.square (b i)) π u (fun i => squareRight (Q i)) := by
  intro β Δ e t g hg r s hr hs
  exact tensor (b := fun z => b (e z))
    (a := fun z => ((Q (e z)).act (π (e z) (g z))).symm)
    (hc.weaken t) (hn.weaken t) (w e t g hg) r s hr hs

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
