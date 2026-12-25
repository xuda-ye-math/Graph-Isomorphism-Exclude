module

public import GITheory.LogSquared.Polar.Hermitian
public import GITheory.LogSquared.Models.PairedWitness

@[expose] public section

/-!
# The special unitary tag over the recognized quadratic extension
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix Module GI.Simple.ClassicalBridge GI.ClassicalGroup
open _root_.CFSG.Open
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] {l m : ℕ}

open GI.Hermitian
variable [Finite F] {p r q : ℕ}

theorem unitary_model [StarRing F] (h : ∀ x : F, star x = x^q) {z : F} (hz : star z ≠ z)
    (hm : 8 ≤ m) : Model (StatedSU m q F) := by
  refine ⟨su_pair h m,?_⟩
  let k := m / 2
  let t := m % 2
  let w : Fin m ≃ Fin k ⊕ Fin k ⊕ Fin t := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]
    unfold k t
    omega)
  obtain ⟨α,ha⟩ := norm_neg_one hz
  obtain ⟨β,hb⟩ := trace_one hz
  let e := coordinates ha β w
  let Z := Fin t → F
  let B : Z → Z → F := pairing starRingAut
  have he : GI.ClassicalGroup.unitary starRingAut (Fin k) B = isometryGroup e := by
    have hh : (fun x y => pairing starRingAut (e x) (e y)) =
        hermitian (ι := Fin k) starRingAut B :=
      funext fun x => funext fun y => GI.Hermitian.standard ha hb w x y
    exact congrArg isometries hh.symm
  have hi : Function.Involutive (starRingAut : F ≃+* F) := star_star
  apply realize e (by rw [Nat.card_fin]; unfold k; omega)
    (by rw [Nat.card_fin]; unfold k; omega) starRingAut (-1) hi
  apply ((unitary_inside starRingAut hi B).derived (by unfold k; omega : 4 ≤ k)).enlarge
  rw [he]
  exact (derived_le e).trans (special_le h e)

theorem frobenius_model (hm : 8 ≤ m) (hp : p.Prime) (hr : 1 ≤ r)
    (hf : Nat.card F = (p^r)^2) : Model (StatedSU m (p^r) F) := by
  let _ := Fintype.ofFinite F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_card_eq_prime_pow
    (show Fintype.card F = p^(r*2) by rw [← Nat.card_eq_fintype_card,hf,pow_mul])
  let _ : StarRing F :=
    { star := iterateFrobenius F p r
      star_involutive := by
        intro x
        change (x ^ (p ^ r)) ^ (p ^ r) = x
        rw [← pow_mul,← pow_two,← hf,Nat.card_eq_fintype_card,FiniteField.pow_card]
      star_mul := fun x y => (map_mul (iterateFrobenius F p r) x y).trans (mul_comm _ _)
      star_add := map_add (iterateFrobenius F p r) }
  obtain ⟨z,hz⟩ := power_moved (hp.two_le.trans (Nat.le_self_pow (by omega) _)) hf
  exact unitary_model (fun _ => rfl) (show star z ≠ z from hz) hm

end GI.LogSquared.Polar
