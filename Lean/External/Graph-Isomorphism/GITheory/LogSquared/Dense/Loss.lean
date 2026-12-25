module

public import GITheory.LogSquared.Dense.Pivot

@[expose] public section

/-!
# A uniform integer loss for five blocks

Take k = floor(n/40). Each of four small blocks has size 2k.
Along either pair of successive rectangles we can afford a loss of
less than k on each of the two pivot spaces.
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F : Type} [Field F] {a b k n r t : ℕ}
abbrev Vec (F : Type) (m : ℕ) := Fin m → F

theorem room {q : ℕ} (hq : 0 < q) (hr : 10000 ≤ r) (hn : 2*r < n)
    (ht : t^r < q^(n*n)) (hk : k = n/40) : t^2 < q^(k*(2*k)) := by
  have ha : n ≤ 41*k := by omega
  have hb : n*n*2 ≤ k*(2*k)*r := by
    calc
      _ ≤ (41*k)*(41*k)*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha ha)
      _ = k*(2*k)*1681 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  apply (Nat.pow_lt_pow_iff_left (by omega : r ≠ 0)).mp
  rw [← pow_mul,Nat.mul_comm 2,pow_mul,← pow_mul q]
  have hh := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr ht
  rw [← pow_mul q] at hh
  exact hh.trans_le (Nat.pow_le_pow_right hq hb)

theorem surplus {q u v : ℕ} (hq : 0 < q) (h : t^2 < q^(k*(2*k)))
    (ha : q^(a*(2*k)) ≤ u*t) (hb : q^((2*k)*(2*k)) ≤ v*t) :
    (q^(a+k))^(2*k) < u*v := by
  apply Nat.lt_of_mul_lt_mul_right (a := t^2)
  calc
    _ < (q^(a+k))^(2*k) * q^(k*(2*k)) :=
      Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = q^(a*(2*k)) * q^((2*k)*(2*k)) := by
      rw [← pow_mul,← pow_add,← pow_add]
      congr 1
      ring
    _ ≤ (u*t)*(v*t) := Nat.mul_le_mul ha hb
    _ = _ := by rw [sq]; ac_rfl

variable [Finite F]

theorem size (S : AddSubgroup (Vec F a)) : Nat.card S ≤ Nat.card F^a := by
  have h := Nat.card_le_card_of_injective (fun x : S => x.val) Subtype.val_injective
  unfold Vec at h
  rwa [Nat.card_fun,Nat.card_fin] at h

theorem rich (ha : k ≤ a)
    (A : AddSubgroup (Fin (2*k) → Vec F a)) (B : AddSubgroup (Fin (2*k) → Vec F (2*k)))
    (h : t^2 < Nat.card F^(k*(2*k)))
    (hu : Nat.card F^(a*(2*k)) ≤ Nat.card A*t)
    (hv : Nat.card F^((2*k)*(2*k)) ≤ Nat.card B*t) :
    ∃ i, Nat.card F^(a-k) < Nat.card (column A i) ∧
      Nat.card F^k < Nat.card (row B i) := by
  obtain ⟨i,hi⟩ := pivot A B (surplus Nat.card_pos h hu hv)
  refine ⟨i,?_,?_⟩
  · by_contra! he
    apply hi.not_ge
    have hh := Nat.mul_le_mul he (size (row B i))
    rwa [← pow_add,show a-k+2*k = a+k by omega] at hh
  by_contra! he
  apply hi.not_ge
  have hh := Nat.mul_le_mul (size (column A i)) he
  rwa [← pow_add] at hh

end GI.LogSquared.Dense
