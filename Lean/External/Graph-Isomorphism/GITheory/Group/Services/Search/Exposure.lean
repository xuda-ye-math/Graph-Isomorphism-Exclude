module

public import GITheory.Group.Services.Search.Atom

@[expose] public section

/-!
# Exposing a nontrivial subnormal subgroup of a given quotient

A smaller faithful permutation domain comes with generators and lifts
back to the original source group. The embedding into the given quotient
is used exclusively in the correctness proof. In a simple quotient this
embedding is necessarily onto.
-/

namespace GI.Service

open Subgroup

variable {G T : Type} [Group G] [Group T]

structure Exposure (φ : G →* T) (n : ℕ) where
  X : Type
  fintype : Fintype X
  eq : DecidableEq X
  degree : Fintype.card X ≤ n
  points : List X
  covers : ∀ x, x ∈ points
  nodup : points.Nodup
  A : Subgroup (Equiv.Perm X)
  nontrivial : Nontrivial A
  gens : List A
  generated : listGroup gens = ⊤
  length : gens.length ≤ n ^ 2
  lift : A → G
  correct : ∃ f : A →* T, Function.Injective f ∧ f.range.IsSubnormal ∧
    ∀ a, φ (lift a) = f a

attribute [instance] Exposure.fintype Exposure.eq Exposure.nontrivial

namespace Exposure

variable {φ : G →* T} {n : ℕ} (E : Exposure φ n)

def domain : Domain E.A E.X where
  ρ := RightAction.ofPerm E.A.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact E.A.subtype_injective
  points := E.points
  covers := E.covers
  nodup := E.nodup

theorem simple [IsSimpleGroup T] : ∃ f : E.A ≃* T, ∀ a, φ (E.lift a) = f a := by
  obtain ⟨f,hi,hs,hf⟩ := E.correct
  have hne : f.range ≠ ⊥ := by
    intro he
    obtain ⟨a,ha⟩ := exists_ne (1 : E.A)
    have hm : f a ∈ f.range := ⟨a,rfl⟩
    rw [he,mem_bot] at hm
    exact ha (hi (hm.trans (map_one f).symm))
  have ht := (hs.eq_bot_or_top_of_isSimpleGroup inferInstance).resolve_left hne
  exact ⟨MulEquiv.ofBijective f ⟨hi,MonoidHom.range_eq_top.mp ht⟩,hf⟩

theorem lifts_atom (a : Atom E.A) : SimpleAt (φ (E.lift a.val)) := by
  obtain ⟨f,hi,hs,hf⟩ := E.correct
  rw [hf]
  have hr : Function.Injective f.rangeRestrict := fun _ _ h => hi (congrArg Subtype.val h)
  exact (a.property.map f.rangeRestrict hr f.rangeRestrict_surjective).up hs

def atom : {g : G // SimpleAt (φ g)} :=
  let a := E.domain.faithfulAtom E.gens E.generated
  ⟨E.lift a.val,E.lifts_atom a⟩

end Exposure
end GI.Service
