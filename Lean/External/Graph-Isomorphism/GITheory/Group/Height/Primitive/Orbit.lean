module

public import GITheory.Group.Height.Subdirect
public import GITheory.Group.Blocks

@[expose] public section

/-!
# Individual transitive projections

A point supplies both a transitive projection and a way to detect a
specified nonidentity element. This avoids a simultaneous choice of
orbit representatives.
-/

namespace GI.Height.Orbit

open GI.RightAction Equiv

variable {G X : Type} [Group G] (ρ : RightAction G X) (x : X)

abbrev points := ↥(Set.range (ρ.act x))

def action : RightAction G (points ρ x) where
  act y g := ⟨ρ.act y g, by
    obtain ⟨a,ha⟩ := y.property
    exact ⟨a*g,by rw [ρ.act_mul,ha]⟩⟩
  act_one _ := Subtype.ext (ρ.act_one _)
  act_mul _ _ _ := Subtype.ext (ρ.act_mul _ _ _)

abbrev project := (action ρ x).toPerm

theorem bound [Finite X] : Nat.card (points ρ x) ≤ Nat.card X :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem transitive : (ofPerm (project ρ x).range.subtype).Transitive := by
  intro y z
  obtain ⟨a,ha⟩ := y.property
  obtain ⟨b,hb⟩ := z.property
  refine ⟨(project ρ x).rangeRestrict (a⁻¹*b),?_⟩
  change ((action ρ x).toPerm (a⁻¹*b))⁻¹ y = z
  rw [inv_toPerm_apply]
  apply Subtype.ext
  change ρ.act y.val (a⁻¹*b) = z.val
  rw [ρ.act_mul,← ha,ρ.act_inv,hb]

theorem detects {g : G} (h : project ρ x g = 1) : ρ.toPerm g x = x := by
  let u : points ρ x := ⟨x,1,ρ.act_one _⟩
  exact congrArg Subtype.val (DFunLike.congr_fun h u)

theorem all [Finite X] [Finite G] {j : ℕ} (hf : Function.Injective ρ.toPerm)
    (h : ∀ x, At j (project ρ x).range) : At j G := by
  apply At.subdirect (H := fun x => (project ρ x).range)
    (fun x => (project ρ x).rangeRestrict) (fun x => (project ρ x).rangeRestrict_surjective) _ h
  intro g hg
  apply hf
  rw [map_one]
  exact Perm.ext fun y => detects ρ y (congrArg Subtype.val (hg y))

end GI.Height.Orbit
