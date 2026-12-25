module

public import GITheory.LogSquared.Positions.MoveUniversal

@[expose] public section

/-!
# Perfect subgroups above a prescribed block system for an arbitrary kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Blocks
variable {Q I : Type} [Group Q] {D S : I → Type} [∀ i, Group (D i)] [∀ i, Group (S i)]
    (A : Blocks Q D S) [Fintype I]
variable {G : Type} [Group G] (π : G →* Q)

variable {J : Type} (r : J ↪ I) (f : I → J)

variable [Finite G] [Fintype J] [∀ i, Group.IsPerfect (D i)]
    [∀ i, IsSimpleGroup (S i)] [∀ i, Group.IsPerfect (S i)] [∀ i, Finite (S i)]
    (main : CFSG) (hp : Surjective π) (hr : LeftInverse f r) (ht : A.Transitive f)
    {b c : ℕ} (hs : ∀ j, Short (⊤ : Subgroup (D (r j))) b)
    (he : ∀ i x, f x = f i → axisBits S x = axisBits S i)
    (L : J → ℕ) (hl : ∀ j, L j ≤ c * (siblings f (r j)).card^2 * axisBits S (r j))
include main hp hr ht hs he hl

theorem from_solvable [Group.IsSolvable π.ker] :
    ∃ B, Uniform π (fun j => (A.put (r j)).range) L b c B := by
  obtain ⟨B,hB,h,hb,hg⟩ := A.choose_all π r f hp hr ht hs
  refine ⟨fun j => B (r j),fun j => hB _,fun j => h _,fun j => hb _,?_⟩
  intro E V _ _ _ _ _ ρ
  have := A.joint_solvable π
  have ho := A.joint_onto π hp
  have hu := fun i => A.inside π (h i)
  have hc := fun i => A.pure π (h i)
  have hn := fun i => A.detected π (h i)
  constructor
  · exact first_blocks ρ _ B _ ho hu main hc hb r
  exact first_weighted ρ _ B _ ho hu main hc hn hb (siblings f)
    (A.compatible π f hp ht B h) (fun i x hx => he i x ((member _ _ _).mp hx))
    r L (separate r f hr) (fun j => same f (r j)) hg hl

theorem realize : ∃ B, Uniform π (fun j => (A.put (r j)).range) L b c B := by
  obtain ⟨K,hK,hk⟩ := small_cover hp
  obtain ⟨B,hB⟩ := A.from_solvable (π.comp K.subtype) r f main hK hr ht hs he L hl
  exact ⟨_,hB.push K.subtype⟩

end Blocks
end Movement

end GI.LogSquared.Positions
end

