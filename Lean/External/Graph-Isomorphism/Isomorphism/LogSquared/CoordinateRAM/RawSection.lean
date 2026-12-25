module

public import Isomorphism.LogSquared.CoordinateRAM.CoverResidual

@[expose] public section

/-! # Matrix arithmetic for unnormalized representatives of the cover -/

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

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsPerfect (G i)] {m : α → ℕ} {u : ∀ i, G i →* Perm (m i)}
    {s : ∀ i, List (G i)} {g : ∀ i, G i}
open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.LogSquared.Classical
variable {H : α → Type} [∀ i, Group (H i)]
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    {r : ∀ i, G i → H i} {t : ∀ i, H i →* A i} {ρ : ∀ i, G i →* H i}

def Seen (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i))
    (t : ∀ i, H i →* A i) (v : ∀ i, H i) :=
  Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (t i (v i)))

def Raw (Γ : Formula.Context α) (u : ∀ i, G i →* Perm (m i))
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)) (t : ∀ i, H i →* A i)
    (r : ∀ i, G i → H i) :=
  ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ x : ∀ z, G (e z), Scan.Table Δ (fun z => u (e z) (x z)) →
      Seen Δ (fun z => b (e z)) (fun z => t (e z)) (fun z => r (e z) (x z)) ∧
      Seen Δ (fun z => b (e z)) (fun z => t (e z)) (fun z => (r (e z) (x z))⁻¹)

theorem product (a : Nonunit.Visible Γ b) {v w : ∀ i, H i}
    (h : Seen Γ b t v) (k : Seen Γ b t w) :
    Seen Γ b t (fun i => v i * w i) :=
  (a.mul _ _ h k).congr fun i =>
    congrArg (row (Coordinates.fromBasis (b i)).tests) (map_mul _ _ _).symm

omit [∀ i, DecidableEq (G i)] [∀ i, Finite (G i)] [∀ i, Group.IsPerfect (G i)] in
theorem brackets (a : Nonunit.Visible Γ b) (w : Raw Γ u b t r)
    {x y : ∀ i, G i} (hx : Scan.Table Γ (fun i => u i (x i)))
    (hy : Scan.Table Γ (fun i => u i (y i))) :
    Seen Γ b t (fun i => ⁅r i (x i),r i (y i)⁆) := by
  obtain ⟨f,l⟩ := w id (Δ := Γ) ⟨id,fun _ _ => rfl⟩ x hx
  obtain ⟨h,k⟩ := w id (Δ := Γ) ⟨id,fun _ _ => rfl⟩ y hy
  exact product a (product a (product a f h) l) k

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
