module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Gate
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Parent

@[expose] public section

/-!
# Detecting the crossing with bounded orbit searches

A traversal of depth b returns at most b representatives exactly
when the index is at most b. Otherwise strict growth forces the
search past the cap. Only the chosen subgroup needs its complete
list of generators.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

open GI.Position.Batches GI.Sift

variable {G : Type*} [Group G] [Finite G]

theorem bounded_iff (J : Subgroup G) [DecidableEq (G ⧸ J)]
    (l : List G) (hl : listGroup l = ⊤) (b : ℕ) :
    (stages (cosets J) (QuotientGroup.mk 1) l b).length ≤ b ↔ J.index ≤ b := by
  let := Fintype.ofFinite (G ⧸ J)
  let a := (QuotientGroup.mk 1 : G ⧸ J)
  rw [← reached_card,Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  refine ⟨fun h => ?_,fun h => (Finset.card_le_univ _).trans h⟩
  have full : reached (cosets J) a l b = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain ⟨g,rfl⟩ := reaches_coset J i
    by_contra he
    exact h.not_gt (strict_growth _ _ _ (g := g) (hl.symm ▸ Subgroup.mem_top _) b he)
  simpa only [show reached (cosets J) (QuotientGroup.mk 1) l b = Finset.univ from full,
    Finset.card_univ] using h

variable {s : ℕ} (π : G →* Equiv.Perm (Fin s)) (hi : Function.Injective π)
    (K : Subgroup G) (k : List K) (hk : listGroup k = ⊤)
    (l : List G) {R : ℕ} (hr : R ≤ K.index)

abbrev cap (s R : ℕ) := max 1 (s^2) * R

def generators :=
  smallGenerators (chosen π K hi hr) (gateTest π _ K k) (gateTest_iff π _ K k hk) l (cap s R)

theorem generators_top (hl : listGroup l = ⊤) (hR : 1 ≤ R) :
    listGroup (generators π hi K k hk l hr) = chosen π K hi hr :=
  (smallGenerators_spec _ _ _ l _ hl (width π K hi hr hR)).1

theorem generators_count (hl : listGroup l = ⊤) (hR : 1 ≤ R) :
    (generators π hi K k hk l hr).length ≤ cap s R * (2*l.length) :=
  (smallGenerators_spec _ _ _ l _ hl (width π K hi hr hR)).2

end GI.Auxiliary.SingleExponential.Components.Covering
