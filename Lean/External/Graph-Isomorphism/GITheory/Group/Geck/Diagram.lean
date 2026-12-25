module

public import GITheory.Group.Geck.Order

@[expose] public section

/-!
# Diagram automorphisms on integral root strings

A root-pairing automorphism preserving the chosen base preserves
predecessors, string lengths and the Cartan coefficients used by the
matrices. In this module the field is immaterial.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base}

structure Diagram (b : P.Base) where
  d : P.Aut
  support : ∀ i, i ∈ b.support ↔ d.indexEquiv i ∈ b.support

namespace Diagram

variable (D : Diagram b)

abbrev root := D.d.indexEquiv

def base : b.support ≃ b.support := D.root.subtypeEquiv D.support

theorem base_val (i : b.support) : (D.base i).val = D.root i := rfl

theorem pairing (i j : ι) :
    P.pairing (D.root i) (D.root j) = P.pairing i j := D.d.toHom.pairing

theorem cartan (i j : b.support) :
    b.cartanMatrix (D.base i) (D.base j) = b.cartanMatrix i j := by
  change P.pairingIn ℤ _ _ = P.pairingIn ℤ _ _
  have he (a c : ι) : P.pairingIn ℤ a c = P.pairing a c := P.algebraMap_pairingIn ℤ a c
  rw [he,he,base_val,base_val,pairing]

theorem map_root (i : ι) : D.d.weightEquiv (P.root i) = P.root (D.root i) :=
  congrFun D.d.root_weightMap i

theorem reflect (i j : ι) :
    P.reflectionPerm (D.root i) (D.root j) = D.root (P.reflectionPerm i j) := by
  apply P.root.injective
  rw [← map_root,P.root_reflectionPerm,P.root_reflectionPerm,
    D.d.weightEquiv_reflection,map_root]

theorem add (i j k : ι) : P.root (D.root k) = P.root (D.root i) + P.root (D.root j) ↔
    P.root k = P.root i + P.root j := by
  rw [← map_root,← map_root,← map_root,← map_add,D.d.weightEquiv.injective.eq_iff]

theorem step_exists (i k : ι) :
    (∃ j, P.root (D.root k) = P.root (D.root i) + P.root j) ↔
      ∃ j, P.root k = P.root i + P.root j := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨j,rfl⟩ := D.root.surjective j
    exact ⟨j,(D.add i j k).mp hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨D.root j,(D.add i j k).mpr hj⟩

theorem prev_map (i k : ι) :
    prev P (D.root i) (D.root k) = D.root (prev P i k) := by
  by_cases he : ∃ j, P.root k = P.root i + P.root j
  · obtain ⟨j,hj⟩ := he
    rw [prev_of_add hj,prev_of_add ((D.add i j k).mpr hj)]
  · have hh := mt (D.step_exists i k).mp he
    unfold prev
    split
    · rename_i ha; exact (hh ha).elim
    · rfl

variable [Fintype ι] [P.IsReduced]

theorem bot (i k : ι) : P.chainBotCoeff (D.root i) (D.root k) = P.chainBotCoeff i k := by
  induction hn : P.chainBotCoeff i k using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases he : ∃ j, P.root k = P.root i + P.root j
    · obtain ⟨j,hj⟩ := he
      rw [bot_of_add hj] at hn
      rw [bot_of_add ((D.add i j k).mpr hj),ih (P.chainBotCoeff i j) (by omega) j rfl,hn]
    · have hh (l m : ι) (h : ¬ ∃ j, P.root m = P.root l + P.root j) :
          P.chainBotCoeff l m = 0 := by
        by_contra hz
        exact h ⟨_,prev_spec (Nat.pos_of_ne_zero hz)⟩
      exact (hh _ _ (mt (D.step_exists i k).mp he)).trans ((hh _ _ he).symm.trans hn)

end Diagram
end GI.Geck
end
