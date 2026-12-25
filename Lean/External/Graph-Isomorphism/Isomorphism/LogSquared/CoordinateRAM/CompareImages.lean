module

public import Isomorphism.LogSquared.CoordinateRAM.DualEntries
public import GITheory.LogSquared.Classical.Listed
public import GITheory.Bound.Layers.Lift

@[expose] public section

/-! # Compare images of a single dual line through their readable entries -/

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
variable (R : ∀ i, ProjectiveRight (K i) (J i) (Dual (K i) (V i)))

theorem compareImages (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (ne : ∀ i, x i ≠ 0) (g t : ∀ i, J i)
    (hg : Entries Γ c b (fun i => (R i).act (g i) (x i)))
    (ht : Entries Γ c b (fun i => (R i).act (t i) (x i))) :
    Num Γ (fun i => bit ((R i).subspaces.act (K i ∙ x i) (g i) =
      (R i).subspaces.act (K i ∙ x i) (t i))) := by
  have nz (l : ∀ i, J i) (i) : (R i).act (l i) (x i) ≠ 0 :=
    fun he => ne i (((R i).act (l i)).injective (he.trans (map_zero _).symm))
  have h := testLines (b := b) (f := fun i => (R i).act (g i) (x i))
    (g := fun i => (R i).act (t i) (x i)) hc hn (@hg) (@ht) (nz g) (nz t)
  exact h.congr fun i => congrArg bit (congrArg₂ Eq
    (line_move (R i) (x i) (g i)).symm (line_move (R i) (x i) (t i)).symm)

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
