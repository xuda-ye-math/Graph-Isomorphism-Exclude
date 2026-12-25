module

public import GITheory.Auxiliary.SingleExponential.Central.Cycles

@[expose] public section

/-!
# The universal property of the alternating presentation

Generate a graph using the standard cycles and their prescribed images.
Projection onto the alternating group is surjective by generation and
injective by the order bound. Inverting that projection supplies the map.
-/

namespace GI.Auxiliary.SingleExponential.Central

open Equiv Subgroup

variable {X Y : Type*} [DecidableEq X] [Fintype X] [Group Y] {a b : X} (hab : a ≠ b)

theorem hom_ext {f g : alternatingGroup X →* Y}
    (h : ∀ i, f (cycle hab i) = g (cycle hab i)) : f = g := by
  have he : (⊤ : Subgroup (alternatingGroup X)) ≤ f.eqLocus g := by
    rw [← generated hab,closure_le]
    rintro _ ⟨i,rfl⟩
    exact h i
  exact MonoidHom.ext fun x => he (mem_top x)

theorem presentation (y : Point a b → Y) (h : Relations y) :
    ∃ f : alternatingGroup X →* Y, ∀ i, f (cycle hab i) = y i := by
  let z := fun i => (cycle hab i,y i)
  let H := closure (Set.range z)
  let p := (MonoidHom.fst (alternatingGroup X) Y).comp H.subtype
  let t := fun i => (⟨z i,subset_closure (Set.mem_range_self i)⟩ : H)
  have hz : Relations z := by
    constructor
    · exact fun i => Prod.ext (cycle_cube hab i) (h.cube i)
    exact fun i j e => Prod.ext (cycle_pair hab i j e) (h.pair i j e)
  have : Finite H := hz.bound.1
  have : Nontrivial X := ⟨a,b,hab⟩
  have hp : Function.Surjective p := by
    rw [← MonoidHom.range_eq_top,eq_top_iff,← generated hab,closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨t i,rfl⟩
  have hb : Nat.card H ≤ Nat.card (alternatingGroup X) := by
    apply le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,← count_points hab]
    exact hz.bound.2
  let e := MulEquiv.ofBijective p ((Nat.bijective_iff_surjective_and_card p).mpr
    ⟨hp,hb.antisymm (Nat.card_le_card_of_surjective p hp)⟩)
  refine ⟨(MonoidHom.snd _ _).comp (H.subtype.comp e.symm.toMonoidHom),fun i => ?_⟩
  change (e.symm (e (t i))).val.2 = y i
  rw [e.symm_apply_apply]

end GI.Auxiliary.SingleExponential.Central
