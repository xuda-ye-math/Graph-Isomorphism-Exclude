module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLargeCenter

@[expose] public section

/-!
# Pass the large quotient through every nontrivial representation of a perfect lift
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.FiniteAlgebra Module
variable {B T E V : Type} [Group B] [Group T] [IsSimpleGroup T] [Finite T]
    [Field E] [AddCommGroup V] [Module E V] {J : Subgroup (V ≃ₗ[E] V)}
    {r : ℕ}

variable [Group.IsPerfect B] (q : B →* T) [Group.IsSolvable q.ker] (ho : Surjective q)

omit [Finite T] in
include ho in
theorem faithful_part {X : Type} [Group X] (u : B →* X) (hn : ¬ ∀ x, u x = 1) :
    ∃ f : u.range →* T, Surjective f ∧ Group.IsSolvable f.ker ∧
      ∀ x, f (u.rangeRestrict x) = q x := by
  have hl : u.ker ≤ q.ker := by
    by_contra he
    have hm : (⊤ : Subgroup B).map q ≤ u.ker.map q := by
      rw [Simple.map_ker_eq_top q ho u he]
      exact le_top
    exact hn fun x => GI.Abelian.Heavy.perfect_le_of_image_le hm (mem_top x)
  obtain ⟨f,hf,hx⟩ := Simple.descend_range u q ho hl
  refine ⟨f,hf,?_,hx⟩
  let v : q.ker →* f.ker := (u.rangeRestrict.comp q.ker.subtype).codRestrict _ (by
    intro x
    change f (u.rangeRestrict x.val) = 1
    rw [hx]
    exact x.property)
  have hv : Surjective v := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := u.rangeRestrict_surjective y
    refine ⟨⟨x,?_⟩,rfl⟩
    rw [MonoidHom.mem_ker,← hx]
    exact hy
  exact Group.isSolvable_of_surjective hv

include ho in
theorem irreducible_center [Finite E] [Finite V] (ρ : LinearRight E B V)
    (hi : Test.Irreducible ρ) (hr : Nat.card V ≤ 2^r) (ht : r^2 < Simple.minIndex T) :
    ∀ x ∈ q.ker, ∀ y, Commute (Test.matrix ρ x) (Test.matrix ρ y) := by
  let u := Test.matrix ρ
  intro x hx y
  change Commute (u x) (u y)
  by_cases he : ∀ z, u z = 1
  · rw [he x]; exact Commute.one_left _
  have _ : Nontrivial V := by
    by_contra! h
    apply he
    intro a
    exact LinearEquiv.ext fun v => Subsingleton.elim _ _
  obtain ⟨f,hf,hs,hh⟩ := faithful_part q ho u he
  have _ : Group.IsPerfect u.range := Group.IsPerfect.ofSurjective
    (f := u.rangeRestrict) u.rangeRestrict_surjective
  have hz : u.rangeRestrict x ∈ f.ker := by rw [MonoidHom.mem_ker,hh]; exact hx
  have hc := large_center f hf (Test.image_irreducible ρ hi) hr ht hz
  exact congrArg Subtype.val (mem_center_iff.mp hc (u.rangeRestrict y)).symm

end Passive

end Mixed
end GI.LogSquared.Positions
end

