module

public import Isomorphism.LogSquared.CoordinateRAM.RawSection

@[expose] public section

/-! # One exact multiplication step from the ordered residual pair -/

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
variable (d : Listed Γ u s) (a : Nonunit.Visible Γ b)
    (w : Raw Γ u b t r) (corr : ∀ i, Words.Correct (r i) (ρ i))

omit [∀ i, DecidableEq (G i)] [∀ i, Finite (G i)] [∀ i, Group.IsPerfect (G i)] in
theorem Raw.pull (w : Raw Γ u b t r) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (v : Inclusion Γ Δ e) :
    Raw Δ (fun z => u (e z)) (fun z => b (e z)) (fun z => t (e z)) (fun z => r (e z)) := by
  intro γ Θ f l
  exact w _ (chain v l)

include d a w corr
theorem Listed.advanceMatrix (hg : Scan.Table Γ (fun i => u i (g i)))
    (k : α → ℕ) (hk : Num Γ k)
    (h : Seen Γ b t (fun i => accumulated (s i) (g i) (ρ i) (k i))) :
    Seen Γ b t (fun i => accumulated (s i) (g i) (ρ i) (k i + 1)) := by
  have hr := d.residualAt (g := g) hg k hk
  obtain ⟨hx,hy⟩ := d.digitsAt (g := g) k hk hr
  have hq := brackets (x := fun i => (digits s g k i).2)
    (y := fun i => (digits s g k i).1) a w hy hx
  exact Word.congr (product a hq h) fun i =>
    congrArg (fun z => row (Coordinates.fromBasis (b i)).tests (t i z))
      (GI.LogSquared.Coordinates.Native.Peel.advance (s i) (g i) (ρ i) (corr i) (k i)).symm

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
