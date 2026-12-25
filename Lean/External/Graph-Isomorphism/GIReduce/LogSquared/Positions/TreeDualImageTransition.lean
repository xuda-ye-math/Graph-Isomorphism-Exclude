module

public import GIReduce.LogSquared.Positions.TreeDualImageRound

@[expose] public section

/-!
# One full label transition with no residual subspace or affine solver hypothesis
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
    {G L : I → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (L i) (T i) (sectionBits r)) (f : ∀ i, H →* G i)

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
    (ctx : Context F H V C) {b : ℕ} (basis : Basis (Fin b) F C) (v v₁ : V)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq H] (domain : Domain H Ω)
    {B : Type} {reply : B → Type} {fee : B → ℕ} {m : ℕ}
    (test : H → Bool) (spec : ∀ u, test u ↔ ∀ i, f i u ∈ (s i).K)
    (roots : List H) (ht : listGroup roots = ⊤)
variable [Fact p.Prime] [FiniteDimensional F V] [Finite F] [Module.Finite F C]
    [Algebra (ZMod p) F] [∀ i, Finite (X i)]
    {Z O : Type} {B₀ : O → PassiveFactor p r} (data : PassiveData P Z B₀)
    (active : List I) (passive : List O)
    (ha : ∀ i, i ∈ active) (hb : ∀ i, i ∈ passive)
    (hj : ∀ g, q g = 1 → (∀ i, x i g = 1) → g = 1)

    {Ξ Λ : Type} [Fintype Ξ] [Fintype Λ] [DecidableEq Ξ] [DecidableEq Λ]

variable (target : Domain (↥(allPassive s f q).range × (∀ i, selectedType s f i)) Ξ) (cover : Domain (nextGroup (retained s f a) ↥(allPassive s f q).range) Λ) (seeds : Seeds (nextGroup (retained s f a) ↥(allPassive s f q).range))
    {k l : ℕ} (base : Basis (Fin k) (ZMod p) F) (space : Basis (Fin l) F V)
include o hw hz hr basis spec ht ha hb hj

def levelTransition :
    Round p (nextGroup (retained s f a) ↥(allPassive s f q).range) (Corrected ctx v v₁)
      (levelLimit r W * (finrank (ZMod p) F * finrank F V)) := by
  classical
  let calls := imageCalls s f q a x d A o hw hz hr ctx basis v v₁ domain test spec roots ht
    data active passive ha hb hj (codePackets (jointRead s f q) p (domain.restrict R))
  exact codedRound (domain.restrict R) target cover (jointRead s f q)
    (inflate (retained s f a) ↥(allPassive s f q).range) (inflate_onto (retained s f a))
    seeds ctx v v₁ domain roots ht basis base space calls

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

