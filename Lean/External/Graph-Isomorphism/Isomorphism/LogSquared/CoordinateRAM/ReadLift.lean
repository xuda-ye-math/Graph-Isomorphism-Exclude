module

public import Isomorphism.LogSquared.CoordinateRAM.AdvanceMatrix

@[expose] public section

/-! # Compute one value of a homomorphic lift without enumerating the matrix group -/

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
theorem readLift (d : Listed Γ u s) (a : Nonunit.Visible Γ b)
    (w : Raw Γ u b t r) (corr : ∀ i, Words.Correct (r i) (ρ i))
    (hg : Scan.Table Γ (fun i => u i (g i))) :
    Seen Γ b t (fun i => ρ i (g i)) := by
  let k := fun i => Nat.card (G i)
  let c := fun i => (Coordinates.fromBasis (b i)).tests
  let f := fun i j => accumulated (s i) (g i) (ρ i) j
  let l := fun i j => row (c i) (t i (f i j))
  have h₀ : Word Γ (fun i => l i 0) := by
    apply a.one.congr
    intro i
    simp only [l,f,initial,map_one,c]
  let Δ := (Γ.bindFin k).adjoin (fun z => l z.1 z.2.val)
  have step : Word Δ (fun z => l z.1 (z.2.val+1)) := by
    have v : Inclusion Γ Δ Sigma.fst := ⟨fun i => some (some i),fun _ _ => rfl⟩
    have inc : Inclusion (Γ.bindFin k) Δ id := ⟨some,fun _ _ => rfl⟩
    have input : Word Δ (fun z => l z.1 z.2.val) := Word.input Δ none
    have idx : Num Δ (fun z => z.2.val) := (Num.finIndex Γ k).weaken inc
    have gh : Scan.Table Δ (fun z => u z.1 (g z.1)) := Word.weaken hg v
    have raw : Raw Δ (fun z => u z.1) (fun z => b z.1) (fun z => t z.1) (fun z => r z.1) :=
      w.pull v
    exact Listed.advanceMatrix (Γ := Δ) (u := fun z => u z.1) (s := fun z => s z.1)
      (g := fun z => g z.1) (ρ := fun z => ρ z.1) (t := fun z => t z.1)
      (b := fun z => b z.1) (r := fun z => r z.1)
      (d.pull v) (a.weaken v) (@raw) (fun z => corr z.1) gh
      (fun z => z.2.val) idx input
  have len := (a.width.add (Num.const Γ 1)).add (a.width.mul a.prime)
  refine (Word.iterateFin (v := l) h₀ d.order step len ?_).congr ?_
  · intro i j _
    exact Coeff.vector_length (c i) (fun h => h (t i (f i j)))
  · intro i
    exact congrArg (fun y => row (c i) (t i y))
      (GI.LogSquared.Coordinates.Native.Peel.last (s i) (d.full i) (g i) (ρ i))

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
