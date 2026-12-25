module

public import GIReduce.LogSquared.Positions.ChartJoint
public import GITheory.LogSquared.Positions.LockedPerfect

@[expose] public section

/-!
# Same-cell correction for a subgroup in a lifted chart
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

theorem correct [Finite D.lifted.ambient] [Finite F] [FiniteDimensional F C]
    {M Y : Subgroup D.lifted.ambient} {U W : Submodule F V} [FiniteDimensional F U]
    (fm : ∀ g, ∀ x : Heavy A w u, (M.subtype g).val.outer x.val = x.val)
    (E : R.Corrections M U) (P : Subgroup S) (hp : (heavy D η fixedNames).eligible r P)
    (hm : ∀ g ∈ P, η g ∈ M)
    {x : U} (hu : U = R.orbitSpan Y x.val) (hc : R.Commutes Y M) {y : V} {z : D.lifted.ambient}
    (h₀ : R.entry (Entry.extra E (heavy D M.subtype fm) (light D M.subtype) r) x W y z)
    (he : ∀ g ∈ P, R.entry (Entry.extra E (heavy D M.subtype fm) (light D M.subtype) r)
      x W y (η g * z)) :
    ∀ g ∈ P, ∃ c : Cˣ, R.move (η g) c x.val = x.val := by
  have := hp.1
  let q := (η.comp P.subtype).codRestrict M (fun g => hm g g.property)
  have hq : (heavy D M.subtype fm).movement q.range ≤ 4*r := by
    have h := hp.2
    rw [← Subgroup.map_top]
    conv at h => lhs; arg 2; rw [← P.range_subtype, ← Subgroup.map_top]
    simp only [Named.movement,Movement.along] at h ⊢
    exact h
  intro g hg
  exact Entry.correct E _ _ r q (joint D M.subtype fm M.subtype_injective) hq hu hc h₀
    (fun a => he a a.property) ⟨g,hg⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

