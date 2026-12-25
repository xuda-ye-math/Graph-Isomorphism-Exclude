module

public import GITheory.Group.Services.Search.Exposure
public import GITheory.Group.Maps.Compute

@[expose] public section

/-!
# Lifting from a computed permutation image

For two faithful domains and a surjection, simultaneous sifting gives
a preimage of each target element. If another map has the same kernel,
the preimages also supply the required embedding of the target.
-/

namespace GI.Service

open Subgroup

variable {G H T X Y : Type*} [Group G] [Group H] [Group T]

theorem lift_embedding (f : G →* H) (φ : G →* T) (lift : H → G)
    (he : f.ker = φ.ker) (hl : ∀ y, f (lift y) = y) (hs : φ.range.IsSubnormal) :
    ∃ q : H →* T, Function.Injective q ∧ q.range.IsSubnormal ∧ ∀ a, φ (lift a) = q a := by
  have hi (a b : G) : φ a = φ b ↔ f a = f b := by
    rw [φ.eq_iff,f.eq_iff,he]
  let q : H →* T := {
    toFun := fun y => φ (lift y)
    map_one' := (hi _ 1).mpr ((hl 1).trans (map_one f).symm) |>.trans (map_one φ)
    map_mul' := fun a b => ((hi _ (lift a*lift b)).mpr
      (by rw [hl,map_mul,hl,hl])).trans (map_mul φ _ _) }
  have hr : q.range = φ.range := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨lift y,rfl⟩
    rintro ⟨x,rfl⟩
    exact ⟨f x,(hi _ _).mpr (hl (f x))⟩
  refine ⟨q,?_,hr.symm ▸ hs,fun _ => rfl⟩
  intro a b hab
  exact (hl a).symm.trans (((hi _ _).mp hab).trans (hl b))

namespace Domain

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (D : Domain G X) (E : Domain H Y) (f : G →* H) (s : List G)

def lift := Paired.lift D.ρ E.ρ D.points E.points (s.map ((MonoidHom.id _).prod f))

theorem lift_eq (hs : listGroup s = ⊤) (hf : Function.Surjective f) (y : H) :
    f (D.lift E f s y) = y := by
  have he : listGroup (s.map ((MonoidHom.id _).prod f)) = equalPairs f (MonoidHom.id H) := by
    rw [listGroup_map,hs,Subgroup.map_top]
    ext ⟨x,z⟩
    rw [mem_equalPairs]
    constructor
    · rintro ⟨g,hg⟩
      change (g,f g) = (x,z) at hg
      rw [Prod.mk.injEq] at hg
      exact (congrArg f hg.1).symm.trans hg.2
    intro h
    exact ⟨x,Prod.ext rfl h⟩
  exact Paired.lift_correct _ _ _ _ D.covers E.covers D.faithful E.faithful _ he y (hf y)

end Domain
end GI.Service
