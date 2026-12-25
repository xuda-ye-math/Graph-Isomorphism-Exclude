module

public import GIReduce.Bound.Small.Work

@[expose] public section

/-!
# Projected intersections after the local listing and index tests

The listed case depends only on the order of the local quotient J.
It permits a large denominator and a large power J^q. The relative
index search handles separate cases, including when one of the two
projected input subgroups is small.
-/

namespace GI.Faithful

open GI.Bound

variable {d k e N : ℕ} {a : Monomial}

def projectedCap (d N : ℕ) := (Scales.mk d).F * N

namespace TopQuestion

variable (t : TopQuestion d)

theorem size_cap (h : t.measure ≤ N) : t.measure ≤ projectedCap d N :=
  h.trans (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos)

theorem visits_cap (h : t.measure ≤ N) : t.visits ≤ (projectedCap d N)^6 := by
  have hn := t.min_measure
  have he : 2^d ≤ projectedCap d N :=
    (Scales.mk d).W_le_F.trans (Nat.le_mul_of_pos_right _ (by omega))
  apply t.visits_bound.trans
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left he _

theorem scans_cap (h : t.measure ≤ N) :
    t.left.generators.length ≤ (projectedCap d N)^2 ∧
      t.right.generators.length ≤ (projectedCap d N)^2 := by
  have hu := t.lists_le.trans ((t.size_cap h).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  omega

theorem space_cap (h : t.measure ≤ N) (hj : t.J.order ≤ projectedCap d N) :
    Nat.card t.Space ≤ (projectedCap d N)^3 := by
  have hb := t.size_cap h
  have hn := t.min_measure.trans hb
  have hp := t.points_bound.trans (Nat.pow_le_pow_left hb 2)
  have hq := t.degree_le.trans hb
  rw [t.space_card]
  exact Tables.Size.add (by omega) hp
    (Tables.Size.mul (Tables.Size.one (show t.q ≤ projectedCap d N by omega)) (Tables.Size.one hj))

end TopQuestion

def BeyondLayers (k N : ℕ) (t : TopQuestion d) : Prop :=
  NeedsLayers k N t ∧ projectedCap d N < t.J.order ∧
    projectedCap d N < Relative.smaller t.left t.right

structure Unlisted (d k : ℕ) where
  run (N : ℕ) (t : TopQuestion d) : BeyondLayers k N t → t.Reply × ℕ

namespace Unlisted

variable (U : Unlisted d k)

def Correct : Prop := ∀ n (t : TopQuestion d) h, t.Good (U.run n t h).1

def Priced (a : Monomial) : Prop :=
  ∀ n t h, (U.run n t h).2 ≤ a.eval (Scales.mk d).F n

def extend (e : ℕ) : Projection d k where
  run n t h :=
    let B := projectedCap d n
    if hj : t.J.order ≤ B then
      (t.listed,SmallWork.full B e t.visits)
    else
      match he : t.scan B with
      | some r => (r,SmallWork.scan B e)
      | none =>
        let hu : B < Relative.smaller t.left t.right :=
          Nat.lt_of_not_ge (fun hle => by
            have hm := (t.scan_iff B).mpr hle
            rw [he] at hm
            contradiction)
        let z := U.run n t ⟨h,lt_of_not_ge hj,hu⟩
        (z.1,SmallWork.scan B e + z.2)

theorem correct (h : U.Correct) : (U.extend e).Correct := by
  intro n t ht
  dsimp only [extend]
  split
  · exact t.listed_good
  split
  · exact t.scan_good ‹_›
  exact h n t _

def charge (e : ℕ) := Monomial.mk (SmallWork.exponent e) (SmallWork.exponent e)

theorem charge_eq (e : ℕ) :
    (charge e).eval (Scales.mk d).F N = projectedCap d N ^ SmallWork.exponent e := by
  rw [projectedCap,mul_pow]
  rfl

theorem priced (hp : U.Priced a) : (U.extend e).Priced ((charge e).plus a) := by
  intro n t ht
  have hn := t.min_measure.trans ht.1.1
  have hb := t.min_measure.trans (t.size_cap ht.1.1)
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos (by omega))
  rw [charge_eq]
  have hs : SmallWork.scan (projectedCap d n) e ≤ projectedCap d n ^ SmallWork.exponent e :=
    Tables.Size.up (by omega) (SmallWork.scan_bound hb e) (by unfold SmallWork.exponent; omega)
  dsimp only [extend]
  split
  · exact (SmallWork.full_bound hb e (t.visits_cap ht.1.1)).trans (Nat.le_add_right _ _)
  split
  · exact hs.trans (Nat.le_add_right _ _)
  exact Nat.add_le_add hs (hp _ _ _)

end Unlisted
end GI.Faithful
