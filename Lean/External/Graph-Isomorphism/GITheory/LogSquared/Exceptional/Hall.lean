module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Pair

@[expose] public section

/-!
# Conjugating two tori inside a subgroup of the Borel
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

variable {G : Type*} [Group G] [Finite G] {H B C : Subgroup G}

theorem hall_inside [IsMulCommutative H] (hh : H ≤ C) (hc : C ≤ B)
    (hp : Nat.Coprime (Nat.card H) (H.relIndex B)) (g : G) (hg : conjSub g H ≤ C) :
    ∃ c ∈ C, c * g ∈ normalizer (H : Set G) := by
  have hi : H.relIndex C ∣ H.relIndex B := ⟨_,(relIndex_mul_relIndex H C B hh hc).symm⟩
  have ha : Nat.Coprime (Nat.card (H.subgroupOf C)) (H.subgroupOf C).index := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hh).toEquiv]
    exact hp.coprime_dvd_right hi
  have he : Nat.card ((conjSub g H).subgroupOf C) = Nat.card (H.subgroupOf C) := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hg).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hh).toEquiv]
    exact (Nat.card_congr ((MulAut.conj g).subgroupMap H).toEquiv).symm
  have : IsMulCommutative (conjSub g H) := by
    unfold conjSub
    infer_instance
  obtain ⟨c,hc'⟩ := hall_conjugate ha he
  have eq := congrArg (fun L : Subgroup C => L.map C.subtype) hc'
  rw [turn_subtype,subgroupOf_map_subtype,subgroupOf_map_subtype,
    inf_of_le_left hg,inf_of_le_left hh] at eq
  refine ⟨c.val,c.property,mem_normalizer_iff_map_conj_eq.mpr ?_⟩
  change conjSub (c.val*g) H = H
  rw [conjSub_mul]
  exact eq

end GI.LogSquared.Exceptional
end

