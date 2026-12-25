module

public import GITheory.Group.Height.Outer.Opposite.Hall
public import GITheory.Group.Height.Outer.Opposite.Orbit

@[expose] public section

/-!
# Normalizing a Sylow subgroup and an abelian complement

For an abelian coprime complement in the normalizer, equal-order Hall
conjugacy restores the complement after the Sylow subgroup has been
restored. No orbit description for the other Sylows is needed.
-/

namespace GI.Height.OuterBudget.Opposite

open Subgroup

variable {G : Type*} [Group G] [Finite G] {U H : Subgroup G} {p : ℕ}

theorem index_dvd_of_sup {A B : Subgroup G} [A.Normal] (h : A ⊔ B = ⊤) :
    B.index ∣ Nat.card A := by
  have hd : A.index ∣ Nat.card B := by
    rw [← relIndex_top_right,← h,relIndex_sup_left]
    exact relIndex_dvd_card _ _
  apply (mul_dvd_mul_iff_left (show A.index ≠ 0 from index_ne_zero_of_finite)).mp
  rw [A.index_mul_card,← B.card_mul_index]
  exact Nat.mul_dvd_mul hd (dvd_refl _)

theorem complement_hall (hH : H ≤ normalizer U) (hN : normalizer (U : Set G) = U ⊔ H)
    (hc : Nat.Coprime (Nat.card U) (Nat.card H)) :
    let N := normalizer (U : Set G)
    Nat.Coprime (Nat.card (H.subgroupOf N)) (H.subgroupOf N).index := by
  intro N
  have hsup : U.subgroupOf N ⊔ H.subgroupOf N = ⊤ := by
    rw [← subgroupOf_sup U.le_normalizer hH,← hN,subgroupOf_self]
  have hd := index_dvd_of_sup hsup
  rw [Nat.card_congr (subgroupOfEquivOfLe U.le_normalizer).toEquiv] at hd
  rw [Nat.card_congr (subgroupOfEquivOfLe hH).toEquiv]
  exact hc.symm.coprime_dvd_right hd

omit [Finite G] in
theorem turn_subtype {N : Subgroup G} (A : Subgroup N) (g : N) :
    (turn A g).map N.subtype = turn (A.map N.subtype) g.val := by
  rw [turn,turn,map_map,map_map]
  rfl

theorem normalize_complement [Fact p.Prime] [IsMulCommutative H]
    (hU : ∃ S : Sylow p G, S.toSubgroup = U) (hH : H ≤ normalizer U)
    (hN : normalizer (U : Set G) = U ⊔ H) (hc : Nat.Coprime (Nat.card U) (Nat.card H))
    (a : MulAut G) : ∃ t : G, MulAut.conj t * a ∈ pair U H := by
  apply normalize hU _ a
  intro b hb
  let N := normalizer (U : Set G)
  have hn : N.map b.toMonoidHom = N := by rw [map_equiv_normalizer_eq,hb]
  have hB : H.map b.toMonoidHom ≤ N := (Subgroup.map_mono hH).trans hn.le
  have he : Nat.card ((H.map b.toMonoidHom).subgroupOf N) = Nat.card (H.subgroupOf N) := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hB).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hH).toEquiv]
    exact (Nat.card_congr (b.subgroupMap H).toEquiv).symm
  obtain ⟨g,hg⟩ := hall_conjugate (complement_hall hH hN hc) he
  have eq := congrArg (fun L : Subgroup N => L.map N.subtype) hg
  rw [turn_subtype,subgroupOf_map_subtype,subgroupOf_map_subtype,
    inf_of_le_left hB,inf_of_le_left hH] at eq
  refine ⟨g.val⁻¹,N.inv_mem g.property,?_⟩
  conv_rhs => rw [← eq,← turn_mul,inv_mul_cancel,turn_one]

end GI.Height.OuterBudget.Opposite
