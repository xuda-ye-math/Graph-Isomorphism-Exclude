module

public import GITheory.Bound.Intersection.Quick

@[expose] public section

/-!
# The remaining direct G3 service

The only external calls here have degree strictly larger than one and at
most a fixed power of P. Neither the inexpensive containment tests nor the
factorial bound resolve them. Each direct answer has a complete coset and
a quadratic compression guarantee.
-/

namespace GI.Faithful

abbrev ceiling (d k : ℕ) : ℕ := (Scales.mk d).P ^ (k + 1)

def NeedsDirect {d : ℕ} (k : ℕ) (x : Input d) : Prop :=
  1 < x.degree ∧ x.degree ≤ ceiling d k ∧
    x.quick = none ∧ ¬ Enumeration.affordable d x.degree

structure Direct (d k : ℕ) where
  run (x : Input d) : NeedsDirect k x → x.Reply × ℕ

namespace Direct

variable {d k a : ℕ} (S : Direct d k)

def Correct : Prop := ∀ (x : Input d) h, x.Good (S.run x h).1

def Priced (e : ℕ) : Prop := ∀ x h, (S.run x h).2 ≤ (Scales.mk d).W ^ e

/-- Reserve a cubic cost in the degree for the elementary operations of
the exhaustive branch. A machine implementation can enlarge this power. -/
def remaining (x : Input d) (hs : x.degree ≤ ceiling d k) : x.Reply × ℕ :=
  if ht : x.degree ≤ 1 then (x.trivialReply, 1) else
  match he : x.quick with
  | some r => (r, 1)
  | none =>
    if ha : Enumeration.affordable d x.degree then
      (Enumeration.intersection x.toInternal,
        Enumeration.charge x.degree.factorial x.left x.right * (x.degree + 2) ^ 3)
    else S.run x ⟨Nat.lt_of_not_ge ht, hs, he, ha⟩

def solve (x : Input d) (hs : x.degree ≤ ceiling d k) : x.Reply × ℕ :=
  let result := S.remaining x hs
  (result.1, Quick.charge x.left x.right + result.2)

theorem correct (h : S.Correct) (x : Input d) (hs : x.degree ≤ ceiling d k) :
    x.Good (S.solve x hs).1 := by
  change x.Good (S.remaining x hs).1
  unfold remaining
  split
  · exact x.trivial_good ‹_›
  split
  · exact x.quick_good ‹_›
  split
  · exact Enumeration.intersection_good _
  · exact h _ _

def exponent (k a : ℕ) := max (64 * ((k + 2) * 8)) (max 16 a) + 1

theorem quick_price (hd : 5 ≤ d) (x : Input d) (hs : x.degree ≤ ceiling d k) :
    Quick.charge x.left x.right ≤ (Scales.mk d).W ^ (64 * ((k + 2) * 8)) := by
  let sc := Scales.mk d
  have h₂ : 2 ≤ sc.P ^ (k + 1) :=
    le_trans sc.two_le_P (Nat.le_self_pow (by omega) _)
  have hx : x.degree + 2 ≤ sc.P ^ (k + 2) := by
    rw [Nat.pow_succ]
    exact le_trans (Nat.add_le_add hs h₂)
      (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ sc.two_le_P)
  apply le_trans x.quick_charge
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left (le_trans hx (Nat.pow_le_pow_left
    (sc.P_le_W_pow (show 2 ≤ d by omega)) _)) _

theorem remaining_price (hd : 5 ≤ d) (h : S.Priced a) (x : Input d)
    (hs : x.degree ≤ ceiling d k) :
    (S.remaining x hs).2 ≤ (Scales.mk d).W ^ (max 16 a) := by
  have hw : 0 < (Scales.mk d).W := Nat.pow_pos (by decide)
  unfold remaining
  split
  · exact Nat.one_le_pow _ _ hw
  split
  · exact Nat.one_le_pow _ _ hw
  split
  · exact le_trans (Enumeration.affordable_weighted x hd ‹_› 3)
      (Nat.pow_le_pow_right hw (le_max_left _ _))
  · exact le_trans (h _ _) (Nat.pow_le_pow_right hw (le_max_right _ _))

theorem priced (hd : 5 ≤ d) (h : S.Priced a) (x : Input d) (hs : x.degree ≤ ceiling d k) :
    (S.solve x hs).2 ≤ (Scales.mk d).F ^ exponent k a := by
  let sc := Scales.mk d
  have ht : 2 ≤ sc.W := Nat.le_self_pow (by change d ≠ 0; omega) _
  have hw : 0 < sc.W := by omega
  apply le_trans _ (Nat.pow_le_pow_left sc.W_le_F _)
  rw [exponent, Nat.pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ ht)
  rw [Nat.mul_two]
  exact Nat.add_le_add
    (le_trans (quick_price hd x hs) (Nat.pow_le_pow_right hw (le_max_left _ _)))
    (le_trans (S.remaining_price hd h x hs) (Nat.pow_le_pow_right hw (le_max_right _ _)))

end Direct

end GI.Faithful
