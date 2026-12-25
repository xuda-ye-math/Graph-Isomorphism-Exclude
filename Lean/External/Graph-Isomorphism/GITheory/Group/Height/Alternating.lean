module

public import GITheory.FPT.Prices
public import GITheory.Group.Height.Product
public import GITheory.Group.Height.Volume

@[expose] public section

/-!
# Alternating prices and the type-I buffer

The three-unit buffer is imposed on the unscaled price. This gives a
strict gap for a smaller type-I support even if the larger degree is
still in the transition range of the minimum.
-/

namespace GI.Height

def multiplier : ℕ := 2^16

namespace Alternating

open GI.Height.Dyadic GI.CFSG

noncomputable section

def coefficient : ℕ := 2^544 * Scale.cube

theorem coefficient_eq : coefficient = 2 ^ (544 + 3 * Scale.shift) := by
  rw [coefficient, Scale.cube_eq, pow_add]

theorem coefficient_ge : 2^544 ≤ coefficient :=
  Nat.le_mul_of_pos_right _ Scale.cube_pos

def orderBits (n : ℕ) := Nat.log 2 (n.factorial / 2)

def massAt (n : ℕ) := min (orderBits n) (altCost n)

def raw (n : ℕ) := min (massAt n) (budget coefficient n)

def price (n : ℕ) := multiplier * raw n

def TypeI (n : ℕ) : Prop := massAt n + 3 ≤ budget coefficient n

instance (n : ℕ) : Decidable (TypeI n) := Nat.decLe _ _

variable {s t : ℕ}

theorem coefficient_pos : 0 < coefficient :=
  by have := coefficient_ge; omega

theorem mass_eq {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (ht : 5 ≤ t) (e : T ≃* alternatingGroup (Fin t)) : mass T = massAt t := by
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [mass.simple,basic_alt_eq ht e,Nat.card_congr e.toEquiv,
    nat_card_alternatingGroup,Nat.card_fin]
  rfl

theorem volume_eq {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (ht : 5 ≤ t) (e : T ≃* alternatingGroup (Fin t)) : volume T = orderBits t := by
  have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [volume.simple,Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
  rfl

theorem raw_le_mass (t : ℕ) : raw t ≤ massAt t := min_le_left _ _

theorem raw_le_budget (t : ℕ) : raw t ≤ budget coefficient t := min_le_right _ _

theorem raw_eq (h : TypeI t) : raw t = massAt t :=
  min_eq_left ((Nat.le_add_right _ _).trans h)

theorem budget_le (h : ¬ TypeI t) : budget coefficient t ≤ raw t + 2 := by
  unfold TypeI at h
  unfold raw
  omega

theorem mass_mono (h : s ≤ t) : massAt s ≤ massAt t :=
  min_le_min (Nat.log_mono_right (Nat.div_le_div_right (Nat.factorial_le h)))
    (by unfold altCost; omega)

theorem raw_mono (hs : 2 ≤ s) (h : s ≤ t) : raw s ≤ raw t :=
  min_le_min (mass_mono h) (Dyadic.mono hs h coefficient_pos)

theorem price_mono (hs : 2 ≤ s) (h : s ≤ t) : price s ≤ price t :=
  Nat.mul_le_mul_left _ (raw_mono hs h)

theorem lower (ht : 2 ≤ t) : 2 ^ 543 ≤ budget coefficient t := by
  have hl := scale_le coefficient ht
  have he := budget_eq coefficient ht
  have := coefficient_ge
  omega

theorem large (ht : 5 ≤ t) (h : ¬ TypeI t) : 2^535 < t := by
  have hb := lower (show 2 ≤ t by omega)
  unfold TypeI massAt altCost at h
  omega

theorem positive (ht : 5 ≤ t) : 0 < raw t := by
  have hl := lower (show 2 ≤ t by omega)
  have hm := mass_mono ht
  have hn : 0 < massAt 5 := by decide
  unfold raw
  omega

theorem tail (a n : ℕ) : a^n ≤ (a+n).factorial := by
  induction n with
  | zero => rw [pow_zero,Nat.add_zero]; exact Nat.factorial_pos a
  | succ n ih =>
    rw [pow_succ',← Nat.add_assoc,Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem saturated (ht : 2^514 ≤ t) : massAt t = altCost t := by
  apply min_eq_right
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  let a := t / 2
  let r := t - a
  have he : a+r = t := by unfold a r; omega
  have ha : 2^513 ≤ a := by unfold a; omega
  have hr : altCost t + 1 ≤ 513*r := by unfold altCost r a; omega
  calc
    _ = 2 ^ (altCost t+1) := (pow_succ _ _).symm
    _ ≤ 2 ^ (513*r) := Nat.pow_le_pow_right (by decide) hr
    _ = (2^513)^r := pow_mul _ _ _
    _ ≤ a^r := Nat.pow_le_pow_left ha _
    _ ≤ (a+r).factorial := tail _ _
    _ = t.factorial := congrArg Nat.factorial he

end

end Alternating
end GI.Height




