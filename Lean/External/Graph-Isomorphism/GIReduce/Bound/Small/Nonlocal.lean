module

public import GIReduce.Bound.Small.Work

@[expose] public section

/-!
# The remaining direct intersection cases

Degree at most d is covered by the equalizer. Independently, a small
relative index in either direction suffices. A call to the residual
algorithm therefore involves a degree strictly larger than d and
both relative indices larger than the single-exponential scan cap.
-/

namespace GI.Faithful

variable {d k e a : ℕ}

namespace Input

variable (x : Input d)

def cap := (Scales.mk d).W * (x.degree + 2)

theorem cap_min (hd : 5 ≤ d) : 16 ≤ x.cap := by
  have hw : 16 ≤ (Scales.mk d).W := Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega : 4 ≤ d)
  exact hw.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem cap_bound (hd : 5 ≤ d) (hs : x.degree ≤ ceiling d k) :
    x.cap ≤ (Scales.mk d).W ^ (1 + 64 * (k+2)) := by
  let sc := Scales.mk d
  have h₂ : 2 ≤ sc.P ^ (k + 1) :=
    le_trans sc.two_le_P (Nat.le_self_pow (by omega) _)
  have hx : x.degree + 2 ≤ sc.P ^ (k + 2) := by
    rw [Nat.pow_succ]
    exact le_trans (Nat.add_le_add hs h₂)
      (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ sc.two_le_P)
  rw [Nat.pow_add,pow_one,pow_mul]
  exact Nat.mul_le_mul_left _ (hx.trans (Nat.pow_le_pow_left (sc.P_le_W_pow (show 2 ≤ d by omega)) _))

theorem visits_cap (h : x.degree ≤ d) : x.visits ≤ x.cap^6 := by
  have hw : 2 ^ x.degree ≤ x.cap := le_trans (Nat.pow_le_pow_right (by decide) h)
    (Nat.le_mul_of_pos_right _ (by omega))
  apply x.visits_bound.trans
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hw _

theorem scans_cap : x.left.generators.length ≤ x.cap^2 ∧ x.right.generators.length ≤ x.cap^2 := by
  have he : x.degree ≤ x.cap := le_trans (Nat.le_add_right _ _)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  exact ⟨x.compact.2.2.1.trans (Nat.pow_le_pow_left he _),
    x.compact.2.2.2.trans (Nat.pow_le_pow_left he _)⟩

end Input

def BeyondDirect (k : ℕ) (x : Input d) : Prop :=
  NeedsDirect k x ∧ d < x.degree ∧ x.cap < Relative.smaller x.left x.right

structure LargeDirect (d k : ℕ) where
  run (x : Input d) : BeyondDirect k x → x.Reply × ℕ

namespace LargeDirect

variable (L : LargeDirect d k)

def Correct : Prop := ∀ (x : Input d) h, x.Good (L.run x h).1

def Priced (a : ℕ) : Prop := ∀ x h, (L.run x h).2 ≤ (Scales.mk d).W^a

def extend (e : ℕ) : Direct d k where
  run x h :=
    if hs : x.degree ≤ d then
      (x.direct, SmallWork.full x.cap e x.visits)
    else
      match he : x.scan x.cap with
      | some r => (r,SmallWork.scan x.cap e)
      | none =>
        let hu : x.cap < Relative.smaller x.left x.right :=
          Nat.lt_of_not_ge (fun hle => by
            have hm := (x.scan_iff x.cap).mpr hle
            rw [he] at hm
            contradiction)
        let z := L.run x ⟨h,lt_of_not_ge hs,hu⟩
        (z.1,SmallWork.scan x.cap e + z.2)

theorem correct (h : L.Correct) : (L.extend e).Correct := by
  intro x hx
  dsimp only [extend]
  split
  · exact x.direct_good
  split
  · exact x.scan_good ‹_›
  exact h x _

def exponent (k e a : ℕ) :=
  max ((1 + 64 * (k+2)) * SmallWork.exponent e) a + 1

theorem priced (hd : 5 ≤ d) (hp : L.Priced a) :
    (L.extend e).Priced (exponent k e a) := by
  intro x hx
  have hW : 2 ≤ (Scales.mk d).W := Nat.le_self_pow (show d ≠ 0 by omega) _
  have h₀ := x.cap_min hd
  have he := x.cap_bound hd hx.2.1
  have hm := Nat.pow_le_pow_left he (SmallWork.exponent e)
  rw [← pow_mul] at hm
  have hr := (Tables.Size.up (by omega : 2 ≤ x.cap) (SmallWork.scan_bound h₀ e)
    (by unfold SmallWork.exponent; omega : 19+e ≤ SmallWork.exponent e)).trans hm
  dsimp only [extend]
  split
  · exact Tables.Size.up hW ((SmallWork.full_bound h₀ e (x.visits_cap ‹_›)).trans hm)
      (by unfold exponent; omega)
  split
  · exact Tables.Size.up hW hr (by unfold exponent; omega)
  exact Tables.Size.plus hW hr (hp x _)

end LargeDirect
end GI.Faithful
