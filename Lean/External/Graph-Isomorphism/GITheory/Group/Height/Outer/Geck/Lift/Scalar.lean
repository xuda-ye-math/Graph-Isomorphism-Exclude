module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-!
# Lifting scalar parameters to a field of characteristic zero

Represent a partial specialization by its graph. The source is the
fraction field of the polynomial ring over the integers with one
variable for each element of the target field. Denominators are
allowed precisely when they have nonzero evaluation.

This construction lets matrix identities use characteristic zero
without dividing by an integer in the target field.
-/

noncomputable section
namespace GI.Geck.Bruhat

structure Specialization (K k : Type*) [Field K] [Field k] where
  rel : K → k → Prop
  zero : rel 0 0
  one : rel 1 1
  add : ∀ {a b x y}, rel a x → rel b y → rel (a+b) (x+y)
  neg : ∀ {a x}, rel a x → rel (-a) (-x)
  mul : ∀ {a b x y}, rel a x → rel b y → rel (a*b) (x*y)
  inv : ∀ {a x}, rel a x → x ≠ 0 → rel a⁻¹ x⁻¹
  single : ∀ {a x y}, rel a x → rel a y → x = y
  onto : ∀ x, ∃ a, rel a x

namespace Specialization

variable {K k : Type*} [Field K] [Field k]

def fractions {R : Type*} [CommRing R] (i : R →+* K) (e : R →+* k)
    (hi : Function.Injective i) (he : Function.Surjective e) :
    Specialization K k where
  rel x y := ∃ a b, e b ≠ 0 ∧ x * i b = i a ∧ y * e b = e a
  zero := ⟨0,1,by simp⟩
  one := ⟨1,1,by simp⟩
  add := by
    rintro x y u v ⟨a,b,hb,hx,hu⟩ ⟨c,d,hd,hy,hv⟩
    refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
    · rw [map_mul,map_add,map_mul,map_mul,← hx,← hy]
      ring
    rw [map_mul,map_add,map_mul,map_mul,← hu,← hv]
    ring
  neg := by
    rintro x u ⟨a,b,hb,hx,hu⟩
    exact ⟨-a,b,hb,by rw [neg_mul,hx,map_neg],by rw [neg_mul,hu,map_neg]⟩
  mul := by
    rintro x y u v ⟨a,b,hb,hx,hu⟩ ⟨c,d,hd,hy,hv⟩
    exact ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,
      by rw [map_mul,map_mul,← hx,← hy]; ring,
      by rw [map_mul,map_mul,← hu,← hv]; ring⟩
  inv := by
    rintro x u ⟨a,b,hb,hx,hu⟩ hn
    have ha : e a ≠ 0 := hu ▸ mul_ne_zero hn hb
    have hx' : x ≠ 0 := by
      intro h
      have h0 : i a = i 0 := by rw [← hx,h,zero_mul,map_zero]
      exact ha (by rw [hi h0,map_zero])
    exact ⟨b,a,ha,by rw [← hx,inv_mul_cancel_left₀ hx'],by rw [← hu,inv_mul_cancel_left₀ hn]⟩
  single := by
    rintro x u v ⟨a,b,hb,hx,hu⟩ ⟨c,d,hd,hy,hv⟩
    have h : a*d = c*b := hi (by rw [map_mul,map_mul,← hx,← hy]; ring)
    apply mul_right_cancel₀ (mul_ne_zero hb hd)
    rw [← mul_assoc,hu,mul_comm (e b),← mul_assoc v,hv,← map_mul,h,map_mul]
  onto := by
    intro u
    obtain ⟨a,rfl⟩ := he u
    exact ⟨i a,a,1,by simp⟩

universe v

theorem exists_lift (k : Type v) [Field k] :
    ∃ (K : Type v) (_ : Field K) (_ : CharZero K), Nonempty (Specialization K k) := by
  let R := MvPolynomial k ℤ
  let K := FractionRing R
  let i := algebraMap R K
  have hi := IsFractionRing.injective R K
  let e : R →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) id
  have he : Function.Surjective e := fun x => ⟨MvPolynomial.X x,MvPolynomial.eval₂Hom_X' _ id x⟩
  exact ⟨K,inferInstance,inferInstance,⟨fractions i e hi he⟩⟩

variable (s : Specialization K k)

theorem ne {a x} (h : s.rel a x) (hx : x ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hx (s.single h s.zero)

theorem pow {a x} (h : s.rel a x) (n : ℕ) : s.rel (a^n) (x^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact s.one
  | succ n ih => rw [pow_succ,pow_succ]; exact s.mul ih h

theorem nat (n : ℕ) : s.rel (n : K) (n : k) := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero]; exact s.zero
  | succ n ih => rw [Nat.cast_succ,Nat.cast_succ]; exact s.add ih s.one

theorem int (z : ℤ) : s.rel (z : K) (z : k) := by
  cases z with
  | ofNat n => change s.rel ((n : ℤ) : K) ((n : ℤ) : k)
               rw [Int.cast_natCast,Int.cast_natCast]
               exact s.nat n
  | negSucc n => simpa using s.neg (s.nat (n+1))

theorem sum {I : Type*} {f : I → K} {g : I → k} (t : Finset I)
    (h : ∀ i, s.rel (f i) (g i)) : s.rel (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact s.zero
  | @insert i t hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact s.add (h i) ih

end Specialization
end GI.Geck.Bruhat
