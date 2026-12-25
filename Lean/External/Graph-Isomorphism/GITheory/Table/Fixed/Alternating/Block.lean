module

public import GITheory.Table.Fixed.Alternating.Factor
public import GITheory.Group.Simple.Alternating.Stabilizer

@[expose] public section

/-!
# A full alternating group on a block

If an element moves a letter of a block, it does not centralize the
alternating subgroup on the block. Every conjugate of this subgroup
normalizes it, because the translated blocks are equal or disjoint.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Service GI.Alternating Equiv Subgroup

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]

structure Block (f : G →* alternatingGroup X) (g : G) (s : Finset X) : Prop where
  large : 5 ≤ s.card
  proper : s.card < Fintype.card X
  moved : ∃ x ∈ s, (f g).val x ≠ x
  full : onLetters s ≤ f.range
  translates : ∀ k, s.map (f k).val.toEmbedding = s ∨ Disjoint (s.map (f k).val.toEmbedding) s

namespace Block

variable {f : G →* alternatingGroup X} {g : G} {s : Finset X} (b : Block f g s)

abbrev part (f : G →* alternatingGroup X) (s : Finset X) := (onLetters s).comap f

theorem supported (a : G) : a ∈ part f s ↔ (f a).val.support ⊆ s := mem_onLetters

include b

theorem normalizes (hf : Function.Injective f) : part f s ≤ (normalizer (part f s : Set G)).normalCore := by
  intro a ha k
  have hs : (f (k * a * k⁻¹)).val.support ⊆ s.map (f k).val.toEmbedding := by
    rw [map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
      Perm.support_conj,Finset.map_subset_map]
    exact (supported a).mp ha
  rcases b.translates k with he | hd
  · exact le_normalizer ((supported _).mpr (he ▸ hs))
  apply centralizer_le_normalizer
  apply mem_centralizer_iff.mpr
  intro h hh
  have hdis := Disjoint.mono hs ((supported _).mp hh) hd
  apply hf
  rw [map_mul f h _,map_mul f _ h]
  exact Subtype.ext (Perm.disjoint_iff_disjoint_support.mpr hdis).commute.symm.eq

theorem moves : g ∉ centralizer (part f s : Set G) := by
  intro hc
  obtain ⟨x,hx,hm⟩ := b.moved
  let y := (f g).val x
  have h : 1 < ((s.erase x).erase y).card := by
    have h₁ := Finset.pred_card_le_card_erase (s := s) (a := x)
    have h₂ := Finset.pred_card_le_card_erase (s := s.erase x) (a := y)
    have := b.large
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp h
  obtain ⟨huy,hu⟩ := Finset.mem_erase.mp hu
  obtain ⟨hvy,hv⟩ := Finset.mem_erase.mp hv
  obtain ⟨hux,hu⟩ := Finset.mem_erase.mp hu
  obtain ⟨hvx,hv⟩ := Finset.mem_erase.mp hv
  let p := swap x u * swap u v
  have hp : p.support = {x,u,v} :=
    Perm.support_swap_mul_swap (by simp [hux.symm,hvx.symm,huv])
  have ht : p.IsThreeCycle := card_support_eq_three_iff.mp
    (by rw [hp]; simp [hux.symm,hvx.symm,huv])
  have he : (⟨p,ht.mem_alternatingGroup⟩ : alternatingGroup X) ∈ onLetters s :=
    mem_onLetters.mpr (hp.symm ▸ Finset.insert_subset hx
      (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)))
  obtain ⟨a,ha⟩ := b.full he
  have ha' : a ∈ part f s := show f a ∈ onLetters s from ha.symm ▸ he
  have hw := congrArg f (mem_centralizer_iff.mp hc a ha')
  rw [map_mul,map_mul,ha] at hw
  have hcomm : Commute p (f g).val := congrArg Subtype.val hw
  have hy : y ∈ p.support := (Perm.mem_support_iff_of_commute hcomm.symm _).mpr
    (show x ∈ p.support by rw [hp]; simp)
  rw [hp] at hy
  exact (show y ∉ ({x,u,v} : Finset X) by simp [show y ≠ x from hm,huy.symm,hvy.symm]) hy

end Block

end GI.Tables.Fixed.Recognition
