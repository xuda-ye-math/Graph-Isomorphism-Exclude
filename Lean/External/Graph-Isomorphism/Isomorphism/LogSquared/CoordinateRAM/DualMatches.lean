module

public import Isomorphism.LogSquared.CoordinateRAM.CompareImages

@[expose] public section

/-! # Schreier comparison on a dual line in the original permutation domain -/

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

open GI.LogSquared.Classical.Natural GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.RAM.First.Affine.Chart Submodule
variable {G J : α → Type} [∀ i, Group (G i)] [∀ i, Group (J i)]
    {m : α → ℕ} {π : ∀ i, G i →* J i} {u : ∀ i, G i →* Perm (m i)}
    {Q : ∀ i, ProjectiveRight (K i) (J i) (V i)}
    {x : ∀ i, Dual (K i) (V i)}
variable (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (inv : InverseTable Γ c b π u Q) (hx : Entries Γ c b x)
    (ne : ∀ i, x i ≠ 0)

include hc hn inv hx ne

theorem dualMatches :
    Seed.Matches Γ (fun i => (dualAction (Q i)).subspaces.comap (π i))
      (fun i => K i ∙ x i) u := by
  intro β Δ e r hr g h hg hh
  have v : Inclusion Γ Δ e := ⟨r,hr⟩
  exact compareImages (fun z => dualAction (Q (e z))) (b := fun z => b (e z))
    (x := fun z => x (e z)) (hc.weaken v) (hn.weaken v) (fun z => ne (e z))
    (fun z => π (e z) (g z)) (fun z => π (e z) (h z))
    (dualEntries hc hn inv hx e v g hg) (dualEntries hc hn inv hx e v h hh)

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
