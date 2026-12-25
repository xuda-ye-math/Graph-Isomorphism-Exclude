module

public import GITheory.Vector.Affine.Principal.LayerUnits
public import GITheory.Vector.Affine.Principal.Pairs

@[expose] public section

/-!
# A characteristic-free letter bound for a projective factor

Conjugation by a unit acts linearly over the commutant. On a layer
whose center equals the commutant, two such actions agree exactly
when the operators have the same projective image.
-/

namespace GI.Vector.Affine.Slots

open Module

variable {E A : Type*} [Field E] [Ring A] [Algebra E A]

theorem conjugate_apply (a : Aˣ) (x : A) : conjugate E a x = ↑a * x * ↑a⁻¹ := rfl

def conjugation (E : Type*) [Field E] [Algebra E A] : Aˣ →* End E A where
  toFun := conjugate E
  map_one' := LinearMap.ext fun x => by simp [conjugate_apply]
  map_mul' a b := LinearMap.ext fun x => by
    simp only [conjugate_apply,mul_apply_eq_comp,mul_inv_rev,Units.val_mul,mul_assoc]

theorem conjugation_eq_one (x : Aˣ) :
    conjugation E x = 1 ↔ ∀ y : A, y * x.val = x.val * y := by
  constructor
  · intro h y
    have he : x.val * y * ↑x⁻¹ = y := LinearMap.congr_fun h y
    exact (congrArg (· * x.val) he).symm.trans (by rw [mul_assoc,Units.inv_mul,mul_one])
  · intro h
    apply LinearMap.ext
    intro y
    change x.val * y * ↑x⁻¹ = y
    rw [← h,mul_assoc,Units.mul_inv,mul_one]

variable {J M : Type*} [Group J] [Group M] {n : ℕ}

theorem alternating_quotient [Module.Finite E A] (T : J →* End E A) (q : J →* M)
    (hq : Function.Surjective q) (hk : ∀ j, T j = 1 ↔ q j = 1)
    (e : alternatingGroup (Fin n) ≃* M) :
    n / 5 ≤ finrank E A ^ 2 := by
  classical
  have he (x y : J) : T x = T y ↔ q x = q y := by
    have ht : T x = T y ↔ T (x⁻¹*y) = 1 := by
      constructor
      · intro h
        rw [map_mul,← h,← map_mul,inv_mul_cancel,map_one]
      · intro h
        have hh := congrArg (T x * ·) h
        rwa [← map_mul,mul_inv_cancel_left,mul_one,eq_comm] at hh
    rw [ht,hk,map_mul,map_inv,inv_mul_eq_one]
  choose r hr using hq
  obtain ⟨a,b,hn,hc⟩ := pairs n
  have hm (i j : Fin (n/5)) :
      T (r (e (a i))) * T (r (e (b j))) = T (r (e (b j))) * T (r (e (a i))) ↔
      a i * b j = b j * a i := by
    rw [← map_mul,← map_mul,he,map_mul,map_mul,hr,hr,← map_mul,← map_mul,e.injective.eq_iff]
  have hi := independent E (fun i => T (r (e (a i)))) (fun i => T (r (e (b i))))
    (fun i h => hn i ((hm i i).mp h)) (fun i j h => (hm i j).mpr (hc i j h))
  rw [sq,← Module.finrank_linearMap]
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

end GI.Vector.Affine.Slots
