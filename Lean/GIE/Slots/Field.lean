module

public import GIE.Slots.Independence

@[expose] public section

/-! # Bounding a root field directly in the coefficient characteristic -/

namespace GIE.Slots

open GI Module

variable {T F K R : Type*} [Group T] [Field F] [Field K] [Ring R] [Algebra K R]
  [Module.Finite K R]

theorem prime_to_root {u : F → T} (inj : Function.Injective u)
    (add : ∀ x y, u (x+y) = u x * u y) (ht : (Nat.card T : K) ≠ 0) :
    (Nat.card F : K) ≠ 0 := by
  let v : Multiplicative F →* T :=
    MonoidHom.mk' (fun a => u a.toAdd) (fun _ _ => add _ _)
  have hv : Function.Injective v := inj.comp Multiplicative.toAdd.injective
  have he := (Nat.card_congr (@Multiplicative.ofAdd F)).trans
    (Nat.card_congr (MonoidHom.ofInjective hv).toEquiv)
  obtain ⟨m,hm⟩ := v.range.card_subgroup_dvd_card
  intro h
  rw [hm,← he,Nat.cast_mul,h,zero_mul] at ht
  exact ht rfl

variable [Finite F]

theorem conjugators (f : T →* R) (hi : Function.Injective f)
    (ht : (Nat.card T : K) ≠ 0) {r : ℕ} (h : PowerScalars T F r) :
    Nat.card (powMonoidHom r : Fˣ →* Fˣ).range ≤ finrank K R := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨u,inj,add,act⟩ := h
  have h0 : u 0 = 1 := by simpa using (add 0 0).symm
  let z : Fˣ →* Fˣ := powMonoidHom r
  let _ := Fintype.ofFinite z.range
  let b (i : z.range) : F := i.val
  have hb : Function.Injective b := fun _ _ e => Subtype.ext (Units.ext e)
  have ha (i : z.range) : ∃ t : T, ∀ x, t * u x = u (b i * x) * t := by
    obtain ⟨c,hc⟩ := i.property
    obtain ⟨t,ht'⟩ := act c
    refine ⟨t,fun x => ?_⟩
    rw [show b i = (i.val : F) from rfl,← hc,show z c = c^r from rfl,
      Units.val_pow_eq_pow_val]
    exact ht' x
  choose t ht' using ha
  change Nat.card z.range ≤ _
  rw [Nat.card_eq_fintype_card]
  refine scalar_bound K b hb (fun i => f (t i)) (U := fun x => f (u x))
    (by rw [h0,map_one]) (fun x y => by rw [add,map_mul]) ?_ ?_ ?_
  · intro i x
    rw [← map_mul,ht',map_mul]
  · intro i he
    rw [← map_mul] at he
    have := mul_right_cancel ((hi he).trans (one_mul (t i)).symm)
    exact one_ne_zero (inj (this.trans h0.symm))
  · rw [← Nat.card_eq_fintype_card]
    exact prime_to_root inj add ht

theorem field_size (f : T →* R) (hi : Function.Injective f)
    (ht : (Nat.card T : K) ≠ 0) {r : ℕ} (hr : 0 < r) (h : PowerScalars T F r) :
    Nat.card F ≤ r * finrank K R + 1 := by
  let z : Fˣ →* Fˣ := powMonoidHom r
  have hn := z.ker.card_mul_index
  rw [Subgroup.index_ker,Nat.card_units] at hn
  have hk : Nat.card z.ker ≤ r :=
    (IsCyclic.card_powMonoidHom_ker Fˣ r).le.trans (Nat.gcd_le_right _ hr)
  have hle : Nat.card F - 1 ≤ r * finrank K R := hn.symm.le.trans
    (Nat.mul_le_mul hk (conjugators f hi ht h))
  omega

theorem root_bound (f : T →* R) (hi : Function.Injective f)
    (ht : (Nat.card T : K) ≠ 0) (hd : 2 ≤ finrank K R) (h : PowerScalars T F 2) :
    Nat.card F ≤ finrank K R ^ 3 := by
  have he := field_size f hi ht (by decide) h
  have hh := Nat.mul_le_mul_right (finrank K R) hd
  have hhh := Nat.mul_le_mul_left (finrank K R * finrank K R) hd
  rw [pow_succ,pow_two]
  omega

end GIE.Slots
