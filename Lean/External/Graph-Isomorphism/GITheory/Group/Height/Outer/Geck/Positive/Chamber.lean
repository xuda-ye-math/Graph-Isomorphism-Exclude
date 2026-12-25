module

public import GITheory.Group.Height.Outer.Geck.Positive.Weyl

@[expose] public section

/-!
# The positive chamber has trivial Weyl stabilizer

The exchange argument deletes one letter when a word sends a positive
root to a negative root. This gives induction by simple reflections
which cross the next wall from its positive side.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N}

theorem weyl_neg_iff (b : P.Base) (w : P.weylGroup) (i : ι) :
    b.IsPos (P.weylGroupToPerm w (P.reflectionPerm i i)) ↔
      ¬b.IsPos (P.weylGroupToPerm w i) := by
  rw [← root_mem_iff, ← P.weylGroup_apply_root, P.root_reflectionPerm,
    P.reflection_apply_self, smul_neg, P.weylGroup_apply_root, neg_root_mem_iff]

/-- Simple reflections in order of application. -/
def simpleWord (b : P.Base) : List b.support → P.weylGroup
  | [] => 1
  | i :: l => simpleWord b l * weylGroup.ofIdx P i

@[simp] theorem simpleWord_nil (b : P.Base) : simpleWord b [] = 1 := rfl

@[simp] theorem simpleWord_cons (b : P.Base) (i : b.support) (l : List b.support) :
    simpleWord b (i :: l) = simpleWord b l * weylGroup.ofIdx P i := rfl

variable [Finite ι] [P.IsReduced]

theorem simpleWord_surjective (b : P.Base) : Function.Surjective (simpleWord b) := by
  intro w
  induction w using weyl_induction_right b with
  | one => exact ⟨[], rfl⟩
  | step i w hw =>
    obtain ⟨l, rfl⟩ := hw
    exact ⟨i :: l, rfl⟩

/-- A positive root which changes sign gives a single deletion in the word. -/
theorem simpleWord_exchange (b : P.Base) (l : List b.support) {j : ι}
    (hj : b.IsPos j) (hn : ¬b.IsPos (P.weylGroupToPerm (simpleWord b l) j)) :
    ∃ l' : List b.support, l'.length + 1 = l.length ∧
      simpleWord b l' = simpleWord b l * weylGroup.ofIdx P j := by
  induction l generalizing j with
  | nil => exact False.elim (hn (by simpa using hj))
  | cons i l ih =>
    by_cases hji : j = i.val
    · subst j
      exact ⟨l, rfl, by rw [simpleWord_cons, mul_assoc, ofIdx_mul_self, mul_one]⟩
    · rw [simpleWord_cons, map_mul, Equiv.Perm.mul_apply, ofIdx_perm] at hn
      obtain ⟨l', hl', he⟩ := ih (isPos_reflect i hj hji) hn
      refine ⟨i :: l', by simp [hl'], ?_⟩
      rw [simpleWord_cons, simpleWord_cons, he, ofIdx_reflect, mul_assoc,
        mul_assoc, ofIdx_mul_self, mul_one, mul_assoc]

/-- Induction using only right steps with positive image of the next simple root. -/
@[elab_as_elim]
theorem weyl_asc_induction (b : P.Base) {p : P.weylGroup → Prop} (w : P.weylGroup)
    (one : p 1) (step : ∀ (i : b.support) (w : P.weylGroup),
      b.IsPos (P.weylGroupToPerm w i) → p w → p (w * weylGroup.ofIdx P i)) : p w := by
  have aux : ∀ n : ℕ, ∀ l : List b.support, l.length ≤ n → p (simpleWord b l) := by
    intro n
    induction n with
    | zero =>
      intro l hl
      have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      rwa [he, simpleWord_nil]
    | succ n ih =>
      rintro (_ | ⟨i, l⟩) hl
      · exact one
      · rw [List.length_cons] at hl
        by_cases hi : b.IsPos (P.weylGroupToPerm (simpleWord b l) i)
        · exact step i _ hi (ih l (by omega))
        · obtain ⟨l', hl', he⟩ := simpleWord_exchange b l
            (Base.isPos_of_mem_support i.property) hi
          rw [simpleWord_cons, ← he]
          exact ih l' (by omega)
  obtain ⟨l, rfl⟩ := simpleWord_surjective b w
  exact aux l.length l le_rfl

theorem weyl_eq_one_of_simple_pos (b : P.Base) {w : P.weylGroup}
    (h : ∀ i : b.support, b.IsPos (P.weylGroupToPerm w i)) : w = 1 := by
  induction w using weyl_asc_induction b with
  | one => rfl
  | step i w hi _ =>
    have he := h i
    rw [map_mul, Equiv.Perm.mul_apply, ofIdx_perm, weyl_neg_iff] at he
    exact False.elim (he hi)

theorem weyl_eq_one_of_pos (b : P.Base) {w : P.weylGroup}
    (h : ∀ i, b.IsPos i → b.IsPos (P.weylGroupToPerm w i)) : w = 1 :=
  weyl_eq_one_of_simple_pos b fun i => h i (Base.isPos_of_mem_support i.property)

theorem weylGroupToPerm_injective (b : P.Base) : Function.Injective P.weylGroupToPerm := by
  intro u v he
  rw [← mul_inv_eq_one]
  refine weyl_eq_one_of_pos b fun i hi => ?_
  rw [map_mul, map_inv, he, mul_inv_cancel]
  exact hi

end GI.Geck.Bruhat

end
