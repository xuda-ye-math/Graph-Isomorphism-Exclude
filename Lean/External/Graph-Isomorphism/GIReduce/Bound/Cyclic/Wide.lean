module

public import GIReduce.Bound.Cyclic.Linear

@[expose] public section

/-!
# Guarding the remaining projection by the cyclic index

The residual service is reached only after the earlier shortcuts
and a new order test on the quotient by the supplied cyclic subgroup.
This last test uses the quotient presentation at exponent one, so it
does not enumerate the quotient when its index is too large.
-/

namespace GI.Faithful

open GI.Bound

variable {d k N e : ℕ} {p : Monomial}

def BeyondPowers (k N : ℕ) (t : TopQuestion d) :=
  BeyondLayers k N t ∧ projectedCap d N < t.J.cyclicIndex

theorem BeyondPowers.large {t : TopQuestion d} (h : BeyondPowers k N t) :
    projectedCap d N < Nat.card (t.J.cover.denote ⧸ t.J.subgroup) := by
  rw [← Subgroup.index_eq_card,← t.J.cyclicIndex_eq]
  exact h.2

theorem BeyondPowers.superlinear {t : TopQuestion d} (hd : 5 ≤ d) (h : BeyondPowers k N t) :
    1 < k := by
  apply Nat.lt_of_not_ge
  intro hl
  exact h.2.not_ge (SmallIndex.fitsPowers hd hl h.1.1.1).2

structure WideQuotient (d k : ℕ) where
  run (N : ℕ) (t : TopQuestion d) : BeyondPowers k N t → t.Reply × ℕ

namespace WideQuotient

variable (A : WideQuotient d k)

def Correct : Prop := ∀ n (t : TopQuestion d) h, t.Good (A.run n t h).1

def Priced (a : Monomial) : Prop :=
  ∀ n t h, (A.run n t h).2 ≤ a.eval (Scales.mk d).F n

def extend (e : ℕ) : Unlisted d k where
  run n t h :=
    let B := projectedCap d n
    let z := if hj : t.J.cyclicIndex ≤ B then t.runPowers e n ⟨h.1.1.1,hj⟩
      else A.run n t ⟨h,lt_of_not_ge hj⟩
    (z.1,SmallWork.scan B e + z.2)

theorem correct (h : A.Correct) : (A.extend e).Correct := by
  intro n t ht
  dsimp only [extend]
  split
  · exact t.runPowers_good e ⟨ht.1.1.1,‹_›⟩
  exact h _ _ _

def price (e : ℕ) (p : Monomial) :=
  (Unlisted.charge e).plus ((CyclicWork.charge e).plus p)

theorem priced (hp : A.Priced p) : (A.extend e).Priced (price e p) := by
  intro n t ht
  have hh := ht.1.1.1
  have h₂ := le_trans (by decide : 2 ≤ 16) (t.min_measure.trans hh)
  have hm := t.min_measure.trans (t.size_cap hh)
  have h₁ := Monomial.plus_eval (CyclicWork.charge e) p (Scales.mk d).F_pos h₂
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
  dsimp only [extend]
  apply Nat.add_le_add
  · rw [Unlisted.charge_eq]
    exact Tables.Size.up (by omega) (SmallWork.scan_bound hm e)
      (by unfold SmallWork.exponent; omega)
  apply le_trans _ h₁
  split
  · exact (t.runPowers_price e ⟨hh,‹_›⟩).trans (Nat.le_add_right _ _)
  exact (hp _ _ _).trans (Nat.le_add_left _ _)

end WideQuotient
end GI.Faithful
