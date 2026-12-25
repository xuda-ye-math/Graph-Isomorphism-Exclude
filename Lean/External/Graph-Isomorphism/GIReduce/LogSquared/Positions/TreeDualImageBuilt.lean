module

public import GIReduce.LogSquared.Positions.TreeDualImageDomain

@[expose] public section

/-!
# Construct both labelled domains from the passive record and the new positions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function
variable {I H P : Type} [Group H] [Group P] {r p : ℕ}
    {G : I → Type} [∀ i, Group (G i)] (fixed : I → PassiveFactor p r)
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (fixed i).G (T i) (sectionBits r)) (f : ∀ i, H →* G i)

variable (q : H →* P)
local notation "U" => axisAt s f
local notation "R" => MonoidHom.ker (gate s f)

variable [∀ i, Fintype (J i)] {w : I → ℕ}
    (a : ∀ i, Account p r (w i) (s i))
local notation "Y" => leaders (axisAt s f)

variable [Fintype I]
    {X : I → Type} [∀ i, Group (X i)] (x : ∀ i, H →* X i)
    {z : I → ℕ} {g : ∀ i, X i →* G i} (d : ∀ i, Stripped (g i) p (z i))
local notation "N" => MonoidHom.ker (jointRead s f q)
local notation "D" => MonoidHom.ker (strippedRead s f q x d)

variable [Fintype ↥(leaders (axisAt s f))]
    (A : Named H I) {t : ℕ}
local notation "d₁" => retained s f a


local notation "M₀" => centralMass s f q x d
variable (o : Outcome s f q a x d A t) {W : ℕ}
    (hw : (∑ i, w i) ≤ W)
    (hz : r.sqrt * (∑ i, Nat.clog 2 (z i)) ≤ 1024 * W)

variable (hr : 0 < r.sqrt)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.LogSquared.Coordinates Module
variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (ctx : Context F H V C) (v v₁ : V)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq H] (domain : Domain H Ω)
    {B : Type} {reply : B → Type} {fee : B → ℕ} {m : ℕ}

variable [Fact p.Prime] [FiniteDimensional F V] [Finite F] [Module.Finite F C]
    [Algebra (ZMod p) F] [∀ i, Finite (X i)]
    {Z O : Type} {B₀ : O → PassiveFactor p r} (data : PassiveData P Z B₀)
    [Fintype Z] [Fintype O] [∀ i j, Finite (T i j)]
    (hj : ∀ g, q g = 1 → (∀ i, x i g = 1) → g = 1)

include o hw hz hr hj in
def buildLevel :
    Round p (nextGroup (retained s f a) ↥(allPassive s f q).range) (Corrected ctx v v₁)
      (levelLimit r W * (finrank (ZMod p) F * finrank F V)) := by
  classical
  let pd := nextPassive data fixed s f q
  let _ : ∀ i, Fintype (Sum.elim B₀ fixed i).G := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (selectedType s f j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (d₁ j).tag.pair.position := fun j => (d₁ j).tag.pair.table
  let left := pairDomain pd (selectedType s f)
  let right := pairDomain pd (fun j => ↥(d₁ j).tag.pair.position)
  let _ := Finite.of_injective _ right.faithful
  let _ := Finite.of_injective _ domain.faithful
  let root := Cut.shortSeeds H
  exact levelTransition s f q a x d A o hw hz hr ctx (Module.finBasis F C) v v₁ domain
    (fun h => decide (∀ i, f i h ∈ (s i).K)) (fun _ => by simp) root.entries root.top
    data Finset.univ.toList Finset.univ.toList (fun _ => by simp) (fun _ => by simp) hj
    left right (Cut.shortSeeds _) (Module.finBasis (ZMod p) F) (Module.finBasis F V)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

