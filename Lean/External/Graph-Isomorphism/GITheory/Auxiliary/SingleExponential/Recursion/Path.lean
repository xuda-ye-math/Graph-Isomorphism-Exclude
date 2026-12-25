module

public import GITheory.Auxiliary.SingleExponential.Recursion.Budget

@[expose] public section

/-!
# Resources along one auxiliary path

Charge a new forest only at a degree decrease. The unused three quarters
of the geometric degree bound pay the new mass and the new forest there.
A path can be concatenated without losing its downstream reserves.
-/

namespace GI.Auxiliary.SingleExponential.Recursion.Size

variable {C : ℕ} {x y z : Size C} {c d e i j b t : ℕ}

def remaining (x : Size C) := x.forest + C * (3 * x.s)

def drops (x : Size C) := x.mass + 768 * x.s

def dimension (c : ℕ) (x : Size C) := 2 ^ (c * (4 * x.s)) * x.M

structure Path (c : ℕ) (x y : Size C) (i d b : ℕ) : Prop where
  degree : y.s ≤ x.s
  normalization : i * 2 ^ y.remaining ≤ 2 ^ x.remaining
  strict : d + y.drops ≤ x.drops
  shrink : b * (y.dimension c) ^ 16 ≤ (x.dimension c) ^ 16
  positive : 0 < b

namespace Path

theorem refl (c : ℕ) (x : Size C) : Path c x x 1 0 1 :=
  ⟨le_rfl, by simp, by simp, by simp, Nat.one_pos⟩

theorem trans (p : Path c x y i d b) (q : Path c y z j e t) :
    Path c x z (i*j) (d+e) (b*t) := by
  refine ⟨q.degree.trans p.degree, ?_, ?_, ?_, Nat.mul_pos p.positive q.positive⟩
  · rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ q.normalization).trans p.normalization
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left q.strict _).trans p.strict
  · rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ q.shrink).trans p.shrink

theorem same (hs : y.s = x.s) (hf : i * 2 ^ y.forest ≤ 2 ^ x.forest)
    (hm : d + y.mass ≤ x.mass) (hb : 0 < b) (hd : b * y.M ^ 16 ≤ x.M ^ 16) :
    Path c x y i d b := by
  refine ⟨hs.le,?_,?_,?_,hb⟩
  · rw [remaining,remaining,hs,pow_add,pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hf
  · rw [drops,drops,hs,← Nat.add_assoc]
    exact Nat.add_le_add_right hm _
  · rw [dimension,dimension,hs,mul_pow,mul_pow,Nat.mul_left_comm b]
    exact Nat.mul_le_mul_left _ hd

theorem cut (h : x.Inherited y) (hm : d + y.mass ≤ x.mass) (hd : y.M ≤ x.M) :
    Path c x y 1 d 1 :=
  same h.same (by rw [one_mul]; exact Nat.pow_le_pow_right (by decide) h.cut) hm
    Nat.one_pos (by rw [one_mul]; exact Nat.pow_le_pow_left hd _)

theorem fresh (hs : 4 * y.s ≤ 3 * x.s) (hd : y.M ≤ 2 ^ (c * x.s) * x.M) :
    Path c x y 1 0 1 := by
  refine ⟨by omega,?_,?_,?_,Nat.one_pos⟩
  · rw [one_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h := Nat.mul_le_mul_left C hs
    have := y.retained
    unfold remaining
    rw [← Nat.mul_assoc, Nat.mul_comm C 4, Nat.mul_assoc] at h
    rw [← Nat.mul_assoc C 3 y.s, Nat.mul_comm C 3, Nat.mul_assoc]
    omega
  · have := y.height
    unfold drops
    omega
  · rw [one_mul]
    apply Nat.pow_le_pow_left
    unfold dimension
    refine (Nat.mul_le_mul_left _ hd).trans ?_
    rw [← Nat.mul_assoc, ← pow_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (by omega)))

theorem fixed (p : Path c x y i d b) (hs : y.s = x.s) :
    i * 2 ^ y.forest ≤ 2 ^ x.forest ∧ d + y.mass ≤ x.mass := by
  have h := p.normalization
  have g := p.strict
  rw [remaining,remaining,hs,pow_add,pow_add,← Nat.mul_assoc] at h
  rw [drops,drops,hs,← Nat.add_assoc] at g
  exact ⟨Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos _), by omega⟩

theorem bounds (p : Path c x y i d b) :
    i ≤ 2 ^ (C * (4 * x.s)) ∧ d ≤ 1024 * x.s ∧ y.M ≤ x.dimension c ∧
    b ≤ (x.dimension c) ^ 16 := by
  have hdim : 0 < y.dimension c := Nat.mul_pos (Nat.two_pow_pos _) y.positive
  refine ⟨?_,?_,?_,(Nat.le_mul_of_pos_right _ (Nat.pow_pos hdim)).trans p.shrink⟩
  · refine ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans p.normalization).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold remaining
    rw [show 4 * x.s = x.s + 3 * x.s by omega, Nat.mul_add]
    exact Nat.add_le_add_right x.retained _
  · have := x.height
    have h := p.strict
    unfold drops at h
    omega
  · have he : y.dimension c ≤ x.dimension c :=
      (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
        ((Nat.le_mul_of_pos_left _ p.positive).trans p.shrink)
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans he

end Path
end GI.Auxiliary.SingleExponential.Recursion.Size
