module

public import GITheory.Group.Simple.Alternating.Support.Fixing
public import GITheory.Group.Simple.Alternating.Support.Relabel
public import GITheory.Group.Simple.Alternating.Support.Packing

@[expose] public section

/-!
# A canonical set of active letters

Two majority tests select at most twenty times one plus the binary
logarithm of the subgroup index. Every even permutation fixing those
letters belongs to the subgroup. Selection uses three-cycle membership
only and is equivariant under arbitrary permutations.
-/

namespace GI.Simple.Support

open GI.Alternating

variable {X : Type*} [Fintype X] [DecidableEq X] (U : Subgroup (alternatingGroup X))
    [DecidablePred (· ∈ U)]

theorem large_inactive {R : Finset X} (hR : 5 ≤ R.card)
    (hh : Fintype.card X + 4 < 2 * R.card) (hl : 3 * Fintype.card X + 4 < 4 * R.card)
    (hc : ∀ s ⊆ R, s.card = 5 → onLetters s ≤ U) {x : X} (hx : x ∈ R) :
    x ∉ active U := by
  have hp : R.erase x ⊆ partners U x := by
    intro y hy
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hy
    apply (mem_partners U _ _).mpr
    have hsub : (R.erase x).erase y ⊆ anchors U y x := by
      intro z hz
      obtain ⟨hzy,hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx,hmz⟩ := Finset.mem_erase.mp hz'
      exact (mem_anchors U _ _ _).mpr (full_triples U hR hc hm hx hmz hne hzy.symm hzx.symm)
    have hw := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx] at hw
    unfold paired
    omega
  have he := Finset.card_le_card hp
  rw [Finset.card_erase_of_mem hx] at he
  rw [inactive]
  omega

theorem active_card : (active U).card ≤ 20 * (1 + Nat.clog 2 U.index) := by
  by_cases h : Fintype.card X ≤ 20 * (1 + Nat.clog 2 U.index)
  · exact (Finset.card_le_univ _).trans h
  obtain ⟨R,hr,hc⟩ := remainder U
  have he := Finset.card_compl_add_card R
  have hl : active U ⊆ Rᶜ := by
    intro x hx
    exact Finset.mem_compl.mpr fun hm =>
      large_inactive U (by omega) (by omega) (by omega) hc hm hx
  exact (Finset.card_le_card hl).trans (hr.trans (by omega))

end GI.Simple.Support
