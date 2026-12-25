module

public import GIReduce.LogSquared.Positions.TreeDualImageProbes

@[expose] public section

/-!
# A full level using only packets over the new image as comparison requests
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
    (send : Packets p (jointRead s f q) reply fee)
include o hw hz hr basis spec ht ha hb hj

def imageCalls :
    Cut.Plan reply fee (mixedSet ctx.action C v v₁)
      (levelLimit r W * (finrank (ZMod p) F * finrank F V)) := by
  let _ := Finite.of_injective _ domain.faithful
  let probes := oldProbes data q x active passive
  have sol := old_solvable data q x active passive ha hb hj
  have h := Cut.joint_subgroup (R).subtype (R).subtype_injective probes sol
  exact joinedImage s f q a x d A o hw hz hr ctx basis v v₁ domain test spec roots ht send
    (affineImage (jointRead s f q) (QuotientGroup.mk' D) (Outcome.layer s f q a x d A o)
      (domain.restrict R) send _ h)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

