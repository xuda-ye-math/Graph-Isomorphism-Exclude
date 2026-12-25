module

public import GIReduce.Bound.Small.Elementary

@[expose] public section

/-!
# I3 restricted to the first projection

The index hypothesis concerns the quotient by the supplied cyclic normal
subgroup. The faithful recursion and all data of its local factor are absent
from this service. Its numerical input N may be any upper bound on the
length of the encoded question.
-/

namespace GI.Faithful

open GI.Bound

variable {d k N : ℕ} {t : TopQuestion d}

def SmallIndex (k N : ℕ) (t : TopQuestion d) : Prop :=
  t.measure ≤ N ∧ t.J.logIndex ≤ (d + 2 + Nat.clog 2 N) ^ k

def NeedsLayers (k N : ℕ) (t : TopQuestion d) : Prop :=
  SmallIndex k N t ∧ t.quick = none ∧ ¬ t.affordable

structure Projection (d k : ℕ) where
  run (N : ℕ) (t : TopQuestion d) : NeedsLayers k N t → t.Reply × ℕ

namespace Projection

variable (S : Projection d k) {p : Monomial}

def Correct : Prop := ∀ n (x : TopQuestion d) h, x.Good (S.run n x h).1

def Priced (a : Monomial) : Prop :=
  ∀ n x h, (S.run n x h).2 ≤ a.eval (Scales.mk d).F n

def remaining (N : ℕ) (t : TopQuestion d) (h : SmallIndex k N t) : t.Reply × ℕ :=
  match he : t.quick with
  | some r => (r, 0)
  | none =>
    if ha : t.affordable then (t.exhaustive, t.exhaustiveCharge)
    else S.run N t ⟨h, he, ha⟩

def solve (N : ℕ) (t : TopQuestion d) (h : SmallIndex k N t) : t.Reply × ℕ :=
  let r := S.remaining N t h
  (r.1, Quick.charge t.left t.right + r.2)

theorem correct (hs : S.Correct) (h : SmallIndex k N t) : t.Good (S.solve N t h).1 := by
  change t.Good (S.remaining N t h).1
  unfold remaining
  split
  · exact t.quick_good ‹_›
  split
  · exact t.exhaustive_good
  · exact hs _ _ _

def price (p : Monomial) : Monomial := Monomial.plus ⟨0, 5⟩ (Monomial.plus ⟨13, 19⟩ p)

theorem priced (hd : 5 ≤ d) (hs : S.Priced p) (h : SmallIndex k N t) :
    (S.solve N t h).2 ≤ (price p).eval (Scales.mk d).F N := by
  let sc := Scales.mk d
  have hn : 2 ≤ N := le_trans (by decide) (le_trans t.min_measure h.1)
  apply le_trans _ (Monomial.plus_eval _ _ sc.F_pos hn)
  apply Nat.add_le_add
  · change _ ≤ sc.F ^ 0 * N ^ 5
    rw [Nat.pow_zero, Nat.one_mul]
    exact le_trans t.quick_charge (Nat.pow_le_pow_left h.1 _)
  apply le_trans _ (Monomial.plus_eval _ _ sc.F_pos hn)
  unfold remaining
  split
  · exact Nat.zero_le _
  split
  · exact le_trans (t.exhaustive_charge hd ‹_›)
      (le_trans (Monomial.mono_size _ _ h.1) (Nat.le_add_right _ _))
  · exact le_trans (hs _ _ _) (Nat.le_add_left _ _)

end Projection

end GI.Faithful
