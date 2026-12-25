module

public import GIReduce.Bound.Cyclic.Wide

@[expose] public section

/-!
# Projected questions with an empty cyclic list

The only external branch has an ordinary quotient with a large local
order and large relative index. The elementary tests are repeated
after changing the denominator because the enlarged inputs can be
cheaper to compare.
-/

namespace GI.Faithful

open GI.Bound

variable {d k N e : ℕ} {a : Monomial}

theorem TopBase.empty_index (J : TopBase d) (h : J.cyclicLifts = []) :
    J.cyclicIndex = J.order := by
  have hb : J.subgroup = ⊥ := by
    rw [TopBase.subgroup,h,List.map_nil]
    simp [listGroup]
  rw [J.cyclicIndex_eq,hb,Subgroup.index_bot,J.order_eq]

structure OrdinaryProjection (d k : ℕ) where
  run (N : ℕ) (t : TopQuestion d) : BeyondPowers k N t → t.J.cyclicLifts = [] → t.Reply × ℕ

namespace OrdinaryProjection

variable (A : OrdinaryProjection d k) {t : TopQuestion d}

def Correct : Prop := ∀ n (x : TopQuestion d) h he, x.Good (A.run n x h he).1

def Priced (p : Monomial) : Prop :=
  ∀ n x h he, (A.run n x h he).2 ≤ p.eval (Scales.mk d).F n

def compare (e N : ℕ) (t : TopQuestion d) (h : NeedsLayers k N t)
    (he : t.J.cyclicLifts = []) : t.Reply × ℕ :=
  let B := projectedCap d N
  if hj : t.J.order ≤ B then
    (t.listed,SmallWork.full B e t.visits)
  else match hs : t.scan B with
    | some r => (r,SmallWork.scan B e)
    | none =>
      let hu : B < Relative.smaller t.left t.right :=
        Nat.lt_of_not_ge (fun hle => by
          have hm := (t.scan_iff B).mpr hle
          rw [hs] at hm
          contradiction)
      let hz : BeyondPowers k N t :=
        ⟨⟨h,lt_of_not_ge hj,hu⟩,by rw [t.J.empty_index he]; exact lt_of_not_ge hj⟩
      let z := A.run N t hz he
      (z.1,SmallWork.scan B e + z.2)

theorem compare_good (ha : A.Correct) (h : NeedsLayers k N t) (he : t.J.cyclicLifts = []) :
    t.Good (A.compare e N t h he).1 := by
  unfold compare
  dsimp only
  split
  · exact t.listed_good
  split
  · exact t.scan_good ‹_›
  exact ha _ _ _ _

theorem compare_price (ha : A.Priced a) (h : NeedsLayers k N t) (he : t.J.cyclicLifts = []) :
    (A.compare e N t h he).2 ≤ ((Unlisted.charge e).plus a).eval (Scales.mk d).F N := by
  have hn := t.min_measure.trans h.1.1
  have hb := t.min_measure.trans (t.size_cap h.1.1)
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos (by omega))
  rw [Unlisted.charge_eq]
  have hs : SmallWork.scan (projectedCap d N) e ≤ projectedCap d N ^ SmallWork.exponent e :=
    Tables.Size.up (by omega) (SmallWork.scan_bound hb e) (by unfold SmallWork.exponent; omega)
  unfold compare
  dsimp only
  split
  · exact (SmallWork.full_bound hb e (t.visits_cap h.1.1)).trans (Nat.le_add_right _ _)
  split
  · exact hs.trans (Nat.le_add_right _ _)
  exact Nat.add_le_add hs (ha _ _ _ _)

def solve (e N : ℕ) (t : TopQuestion d) (h : SmallIndex k N t)
    (he : t.J.cyclicLifts = []) : t.Reply × ℕ :=
  let z := match hq : t.quick with
    | some r => (r,0)
    | none =>
      if ha : t.affordable then (t.exhaustive,t.exhaustiveCharge)
      else A.compare e N t ⟨h,hq,ha⟩ he
  (z.1,Quick.charge t.left t.right + z.2)

theorem good (ha : A.Correct) (h : SmallIndex k N t) (he : t.J.cyclicLifts = []) :
    t.Good (A.solve e N t h he).1 := by
  dsimp only [solve]
  split
  · exact t.quick_good ‹_›
  split
  · exact t.exhaustive_good
  exact A.compare_good ha _ _

def price (e : ℕ) (p : Monomial) := Projection.price ((Unlisted.charge e).plus p)

theorem priced (hd : 5 ≤ d) (ha : A.Priced a) (h : SmallIndex k N t)
    (he : t.J.cyclicLifts = []) :
    (A.solve e N t h he).2 ≤ (price e a).eval (Scales.mk d).F N := by
  have hn : 2 ≤ N := le_trans (by decide) (t.min_measure.trans h.1)
  unfold price Projection.price
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
  dsimp only [solve]
  apply Nat.add_le_add
  · change _ ≤ (Scales.mk d).F ^ 0 * N ^ 5
    rw [Nat.pow_zero,Nat.one_mul]
    exact t.quick_charge.trans (Nat.pow_le_pow_left h.1 _)
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
  split
  · exact Nat.zero_le _
  split
  · exact (t.exhaustive_charge hd ‹_›).trans
      ((Monomial.mono_size _ _ h.1).trans (Nat.le_add_right _ _))
  exact (A.compare_price ha _ _).trans (Nat.le_add_left _ _)

end OrdinaryProjection
end GI.Faithful
