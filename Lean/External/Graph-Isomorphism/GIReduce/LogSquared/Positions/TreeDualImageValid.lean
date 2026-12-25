module

public import GIReduce.LogSquared.Positions.TreeDualImageArrival

@[expose] public section

/-!
# Certify every comparison in the level program, including unvisited branches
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
structure Level (p r W u : ℕ) [Fact p.Prime] (Z α : Type) (budget : ℕ) where
  O : Type
  [old : Fintype O]
  B : O → PassiveFactor p r
  P : Type
  [group : Group P]
  data : PassiveData P Z B
  I : Type
  [slots : Fintype I]
  T : I → Type
  [groups : ∀ i, Group (T i)]
  [finite : ∀ i, Finite (T i)]
  pieces : ∀ i, Piece (T i) p r
  round : Round p (nextGroup pieces P) α budget
  valid : ∀ i, Inherited pieces (round.task i) W u B

attribute [instance] Level.old Level.group Level.slots Level.groups Level.finite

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

variable [slots : Fintype ↥(leaders (axisAt s f))]
    (A : Named H I) {t : ℕ}
local notation "d₁" => retained s f a


local notation "M₀" => centralMass s f q x d
variable (o : Outcome s f q a x d A t) {W : ℕ}
    (hz : r.sqrt * (∑ i, Nat.clog 2 (z i)) ≤ 1024 * W)

variable (hr : 0 < r.sqrt)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.LogSquared.Coordinates Module
variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (ctx : Context F H V C) (v v₁ : V)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq H] (domain : Domain H Ω)

variable [Fact p.Prime] [FiniteDimensional F V] [Finite F] [Module.Finite F C]
    [Algebra (ZMod p) F] [∀ i, Finite (X i)]
    {Z O : Type} {B₀ : O → PassiveFactor p r} (data : PassiveData P Z B₀)
    [Fintype Z] [Fintype O] [∀ i j, Finite (T i j)]
    (hj : ∀ g, q g = 1 → (∀ i, x i g = 1) → g = 1)

variable (he : ∀ i, passiveWidth (fixed i) = (a i).fixedWidth)
    (hall : (∑ i, passiveWidth (B₀ i)) + (∑ i, w i) ≤ W)
    (ht : 64 * Named.orderRate ≤ t)

include o hz hr hj he hall ht in
def certifiedLevel :
    Level p r W (A.squareCost / 2) Z (Corrected ctx v v₁)
      (levelLimit r W * (finrank (ZMod p) F * finrank F V)) where
  O := O ⊕ I
  B := Sum.elim B₀ fixed
  P := (allPassive s f q).range
  data := nextPassive data fixed s f q
  I := ↥(leaders (axisAt s f))
  T := selectedType s f
  pieces := retained s f a
  round := buildLevel fixed s f q a x d A o ((Nat.le_add_left _ _).trans hall) hz hr
    ctx v v₁ domain data hj
  valid _ := arrival fixed s f q a x d A o data he hall ht _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

