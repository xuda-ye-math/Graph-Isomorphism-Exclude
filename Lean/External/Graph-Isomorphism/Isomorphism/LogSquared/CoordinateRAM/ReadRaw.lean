module

public import Isomorphism.LogSquared.CoordinateRAM.ReadSection
public import Isomorphism.LogSquared.CoordinateRAM.InverseRead

@[expose] public section

/-! # Obtain both directions of a raw lift from the positive matrix table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

namespace CoverPlay

open GI.LogSquared.Coordinates.Native.Peel
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine
open scoped commutatorElement

open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.LogSquared.Classical.Natural

variable {G J : α → Type} [∀ i, Group (G i)] [∀ i, Group (J i)]
    [∀ i, DecidableEq (G i)] [∀ i, Fintype (G i)] [∀ i, Group.IsPerfect (G i)]
    {m : α → ℕ} {u : ∀ i, G i →* Perm (m i)}
    {s : ∀ i, List (G i)} {g : ∀ i, G i}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {K V : α → Type} [∀ i, Field (K i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (K i) (V i))}
    {Q : ∀ i, ProjectiveRight (K i) (J i) (V i)} {π : ∀ i, G i →* J i}
variable [∀ i, FiniteDimensional (K i) (V i)]

def Matrices (Γ : Formula.Context α) (u : ∀ i, G i →* Perm (m i))
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (K i) (V i)))
    (Q : ∀ i, ProjectiveRight (K i) (J i) (V i)) (π : ∀ i, G i →* J i) :=
  ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ x : ∀ z, G (e z), Scan.Table Δ (fun z => u (e z) (x z)) →
      Word Δ (fun z => row (Coordinates.fromBasis (b (e z))).tests
        ((Q (e z)).act (π (e z) (x z))).toLinearMap)

omit [∀ i, Group.IsPerfect (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] in
theorem toRaw (hm : Num Γ m) (a : Nonunit.Visible Γ b) (w : Matrices Γ u b Q π) :
    Raw Γ u b (fun i => underlying (K i) (V i)) (fun i => raw (Q i) (π i)) := by
  intro β Δ e v x hx
  let f := fun z => raw (Q (e z)) (π (e z)) (x z)
  have h : Word Δ (fun z => row (Coordinates.fromBasis (b (e z))).tests (f z).toLinearMap) := by
    have hi : Scan.Table Δ (fun z => u (e z) ((x z)⁻¹)) := by
      simp only [map_inv]
      exact hx.inv (hm.weaken v)
    apply (w e v (fun z => (x z)⁻¹) hi).congr
    intro z
    simp only [raw,f,map_inv]
  refine ⟨h,?_⟩
  exact (CornerPlay.inner (a.weaken v) (fun z => (f z).toLinearMap) h).congr fun z =>
    congrArg (row (Coordinates.fromBasis (b (e z))).tests)
      (GI.LogSquared.Coordinates.Native.Corners.exactInverse _ (f z))

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
