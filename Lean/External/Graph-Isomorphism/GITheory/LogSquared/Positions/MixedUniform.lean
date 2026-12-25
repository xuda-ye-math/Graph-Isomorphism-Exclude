module

public import GITheory.LogSquared.Positions.MixedLight

@[expose] public section

/-!
# Common lifts with a separate cost for actions on moving summands
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open Module GI.FiniteAlgebra RankLayer
variable {J G : Type} [Group G] [Fintype J]

def Visible (B : J → Subgroup G) (L : J → ℕ) (b c t : ℕ) : Prop :=
  ∀ {X : Type} [Finite X] (u : G →* Equiv.Perm X) {s : ℕ}, Nat.card X ≤ 2^s →
    ∀ {E V : Type} [Field E] [AddCommGroup V] [Module E V] [Finite E] [Finite V]
      (ρ : LinearRight E G V), u.ker ≤ ρ.vectors.toPerm.ker →
      ∑ j, L j * amount ρ (B j) ≤
        c*s*t * (2*b*((Nat.clog 2 (finrank E V)*exponent) * finrank E V))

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


theorem mixed [Group.IsSolvable π.ker] {t : ℕ} (hw : ∀ j, L j ≤ t^2) :
    ∃ B, Uniform π (fun j => (A.put (r j)).range) L b c B ∧ Visible B L b c t := by
  obtain ⟨B,hB,h,hb,hg⟩ := A.choose_all π r f hp hr ht hs

  have := A.joint_solvable π
  have ho := A.joint_onto π hp
  have hu' := fun i => A.inside π (h i)
  have hc := fun i => A.pure π (h i)
  have hn := fun i => A.detected π (h i)
  refine ⟨fun j => B (r j),⟨fun j => hB _,fun j => h _,fun j => hb _,?_⟩,?_⟩
  · intro E V _ _ _ _ _ ρ
    constructor
    · exact first_blocks ρ _ B _ ho hu' main hc hb r
    exact first_weighted ρ _ B _ ho hu' main hc hn hb (siblings f)
      (A.compatible π f hp ht B h) (fun i x hx => he i x ((member _ _ _).mp hx))
      r L (separate r f hr) (fun j => same f (r j)) hg hl
  intro X _ u s hx E V _ _ _ _ _ ρ hu
  exact first_light ρ _ B _ ho hu' main hc hb (siblings f) r u hu hx
    L (separate r f hr) hg hl hw

end Blocks
end Movement

end GI.LogSquared.Positions
end

