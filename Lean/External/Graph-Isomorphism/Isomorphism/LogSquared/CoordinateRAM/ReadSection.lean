module

public import Isomorphism.LogSquared.CoordinateRAM.ReadLift
public import GIReduce.LogSquared.Coordinates.DualReader

@[expose] public section

/-! # Recover the exact section prescribed by the perfect-cover reader -/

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

def underlying (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    (V ≃ₗ[K] V) →* End K V where
  toFun e := e.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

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

theorem readSection (d : Listed Γ u s) (a : Nonunit.Visible Γ b)
    (w : Raw Γ u b (fun i => underlying (K i) (V i)) (fun i => raw (Q i) (π i)))
    (split : ∀ i, Splits (Q i) (π i)) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests
      (reader (split i) (d.full i) (g i)).toLinearMap) :=
  readLift (g := g) (ρ := fun i => reader (split i) (d.full i))
    (t := fun i => underlying (K i) (V i)) (r := fun i => raw (Q i) (π i))
    d a (@w) (fun i => exactReader (Q i) (π i) (split i) (d.full i)) hg

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
