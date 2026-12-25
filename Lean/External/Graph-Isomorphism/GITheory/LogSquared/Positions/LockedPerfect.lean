module

public import GITheory.LogSquared.Positions.LockedAlgebra

@[expose] public section

/-!
# Recover the exact correction from two entries in the same mixed cell
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
namespace Entry
open Module GI.Position GI.Position.Batches
variable {F V C H I Q : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    {D : Context F H V C} {M Y : Subgroup H} {U W : Submodule F V}
    [Fintype I] [Group Q] (E : D.Corrections M U) (A : Named M I) (f : M →* Q)
    (r : ℕ)

theorem correct [Finite M] [Finite F] [FiniteDimensional F U] [FiniteDimensional F C]
    {P : Type} [Group P] [Group.IsPerfect P] (p : P →* M) (hj : JointFaithful A f)
    (hp : A.movement p.range ≤ 4*r)
    {x : U} (hu : U = D.orbitSpan Y x.val) (hc : D.Commutes Y M) {y : V} {z : H}
    (h₀ : D.entry (extra E A f r) x W y z)
    (he : ∀ g, D.entry (extra E A f r) x W y ((p g).val * z)) :
    ∀ g, ∃ c : Cˣ, D.move (p g).val c x.val = x.val := by
  have h (g : P) := D.same_cell (he g) h₀ (p g).property hu hc
    (central E A f r hc) (induced_le E A f r) E
  let q := (M.subtype.comp p).codRestrict (D.batchGroup M U) (fun g => (h g).choose)
  have : Group.IsPerfect q.range := perfect_image q.rangeRestrict q.rangeRestrict_surjective
  have hr : q.range.map (inclusion D M U) = p.range := by
    rw [← MonoidHom.range_comp]
    rfl
  have hm : (A.onGroup (inclusion D M U)).movement q.range ≤ 4*r := by
    rw [← hr] at hp
    simp only [Named.movement,Movement.along] at hp
    exact hp
  have hl : ∀ k ∈ q.range, (E.lift k).val ∈ extra E A f r := by
    rintro _ ⟨g,rfl⟩
    exact (h g).choose_spec
  intro g
  exact D.corrects (E.carries (q g)) x
    (separates E A f r hj q.range hm hl (q g) ⟨g,rfl⟩)

end Entry
end Mixed

end GI.LogSquared.Positions
end

