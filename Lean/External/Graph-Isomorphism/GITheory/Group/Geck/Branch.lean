module

public import GITheory.Group.Geck.Frobenius

@[expose] public section

/-!
# Finding a long fixed root in a simply laced diagram

Symmetry of the Cartan matrix extends from the base to every root.
A unique trivalent vertex of the diagram is consequently a long
root fixed by every diagram automorphism.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base}

theorem cartan_pairing (i j : b.support) : b.cartanMatrix i j = P.pairing i j :=
  P.algebraMap_pairingIn ℤ i j

theorem pairing_reflect (P : RootPairing ι ℤ M N) (i j k : ι) :
    P.pairing (P.reflectionPerm k i) j = P.pairing i j - P.pairing i k * P.pairing k j := by
  rw [← P.root_coroot'_eq_pairing,P.root_reflectionPerm,P.reflection_apply_root,
    map_sub,map_smul,P.root_coroot'_eq_pairing,P.root_coroot'_eq_pairing,smul_eq_mul]

def SimplyLaced (b : P.Base) : Prop := ∀ i j, b.cartanMatrix i j = b.cartanMatrix j i

variable [Fintype ι] [P.IsReduced]

theorem SimplyLaced.pairing (h : SimplyLaced b) (j : ι) (i : b.support) :
    P.pairing j i = P.pairing i j := by
  let _ := torsionFree P
  suffices ∀ i : b.support, P.pairing j i = P.pairing i j from this i
  refine b.induction_reflect j (p := fun j => ∀ i : b.support,
    P.pairing j i = P.pairing i j) ?_ ?_ ?_
  · intro k hk l
    rw [P.pairing_reflectionPerm_self_left,P.pairing_reflectionPerm_self_right,hk]
  · intro k hk l
    simpa only [cartan_pairing] using h ⟨k,hk⟩ l
  · intro k t hk ht l
    have ht' : P.pairing t l = P.pairing l t := by
      simpa only [cartan_pairing] using h ⟨t,ht⟩ l
    rw [P.pairing_reflectionPerm,pairing_reflect,pairing_reflect,
      hk l,ht',hk ⟨t,ht⟩,mul_comm]

theorem SimplyLaced.long (h : SimplyLaced b) (i : b.support) : Long P i := by
  let _ := torsionFree P
  intro j hj hm
  have he : P.root j ≠ -P.root i := by
    intro he
    apply hm
    apply P.root.injective
    rw [he,P.root_reflectionPerm,P.reflection_apply_self]
  have hw : P.coxeterWeightIn ℤ j i < 4 :=
    lt_of_le_of_ne (P.coxeterWeightIn_le_four ℤ j i) (P.coxeterWeightIn_ne_four ℤ hj he)
  have hh : P.coxeterWeightIn ℤ j i = P.pairing j i * P.pairing i j :=
    P.algebraMap_coxeterWeightIn ℤ j i
  rw [hh,← h.pairing j i] at hw
  constructor <;> nlinarith

def Neighbour (i j : b.support) : Prop := j ≠ i ∧ b.cartanMatrix i j ≠ 0

def Branch (i : b.support) : Prop := Nat.card {j // Neighbour i j} = 3

omit [Fintype ι] [P.IsReduced] in
theorem Diagram.branch (D : Diagram b) (i : b.support) : Branch i ↔ Branch (D.base i) := by
  have hs : ∀ j, Neighbour i j ↔ Neighbour (D.base i) (D.base j) := by
    intro j
    simp only [Neighbour,D.cartan]
    exact and_congr (not_congr D.base.injective.eq_iff).symm Iff.rfl
  unfold Branch
  rw [Nat.card_congr (D.base.subtypeEquiv hs)]

theorem Diagram.fixed_vertex (D : Diagram b) (h : SimplyLaced b)
    (hu : ∃! i : b.support, Branch i) : ∃ i : b.support, Long P i.val ∧ D.base i = i := by
  obtain ⟨i,hi,he⟩ := hu
  exact ⟨i,h.long i,he (D.base i) ((D.branch i).mp hi)⟩

end GI.Geck
end
