module

public import GITheory.Group.Linear.CentralAutomorphisms
public import GITheory.Group.Linear.Degree

@[expose] public section

/-!
# Automorphism bound from a small central quotient

Let d be the order of the central quotient. An automorphism determines
automorphisms of the center and its quotient. The cyclic center has
at most its own order in automorphisms, and there are at most d
possibilities in the kernel.
-/

namespace GI.Linear

namespace Aut

open Subgroup

theorem cyclic_card (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nat.card (MulAut G) ≤ Nat.card G := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := G)
  apply Nat.card_le_card_of_injective (fun e : MulAut G => e x)
  intro e f he
  apply MulEquiv.ext
  intro g
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hx g)
  rw [map_zpow,map_zpow,show e x = f x from he]

theorem card (G : Type*) [Group G] [Finite G] {R : Type*} [CommRing R] [IsDomain R]
    (φ : center G →* R) (hi : Function.Injective φ) :
    Nat.card (MulAut G) ≤ Nat.card (center G) *
      Nat.card (G ⧸ center G)^(Nat.log 2 (Nat.card (G ⧸ center G)) + 1) := by
  have := isCyclic_of_injective_ringHom φ hi
  rw [card_eq_card_quotient_mul_card_subgroup (pair G).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (pair G)).toEquiv,
    pow_succ,← mul_assoc]
  apply Nat.mul_le_mul _ (ker_card G φ hi)
  apply (card_le_card_group (pair G).range).trans
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (cyclic_card _) (automorphism_count _)

end Aut

namespace Core

open Subgroup

theorem center_eq {G : Type*} [Group G] {A E : Subgroup G} (h : Core A E) :
    Subgroup.center E = A.subgroupOf E := by
  ext x
  rw [mem_center_iff,mem_subgroupOf]
  constructor
  · intro hx
    apply h.center
    refine ⟨x.property,mem_centralizer_iff.mpr ?_⟩
    exact fun g hg => congrArg Subtype.val (hx ⟨g,hg⟩)
  · intro hx g
    exact Subtype.ext (mem_centralizer_iff.mp (h.central hx) _ g.property)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]
    {H : Subgroup (V ≃ₗ[K] V)} {A E : Subgroup H} [A.Normal]
    (h : Core A E) (hp : Primitive H)

include h hp

theorem automorphisms :
    Nat.card (MulAut E) ≤ Nat.card A *
      Nat.card (E ⧸ A.subgroupOf E)^(Nat.log 2 (Nat.card (E ⧸ A.subgroupOf E)) + 1) := by
  have := h.abelian
  obtain ⟨R,_,_,φ,hi⟩ := Scalar.domain A hp
  let e := (MulEquiv.subgroupCongr h.center_eq).trans (subgroupOfEquivOfLe h.le)
  have he := Aut.card E (φ.comp e.toMonoidHom) (hi.comp e.injective)
  rw [Nat.card_congr e.toEquiv,Nat.card_congr
    (QuotientGroup.quotientMulEquivOfEq h.center_eq).toEquiv] at he
  exact he

end Core
end GI.Linear
