module

public import GITheory.Group.Semisimple.Orders

@[expose] public section

/-!
# A linear cover with an additive root

The field of the representation may be a proper subfield of the root
field. Only the size of the representation space enters the estimate.
-/

namespace GI.Simple

variable {T G V F E : Type*} [Group T] [Group G] [AddCommGroup V]
  [Field F] [Module F V] [Finite V] {d a m i : ℕ}

/-- Evaluating on one basis bounds the order of any linear cover. -/
theorem linear_order [Finite G] (f : G → V →ₗ[F] V)
    (hf : Function.Injective f) (q : G →* T) (hq : Function.Surjective q) :
    Nat.card T ≤ Nat.card V ^ Module.finrank F V := by
  let _ := Module.Finite.of_finite (R := F) (M := V)
  let b := Module.finBasis F V
  let t (g : G) (j : Fin (Module.finrank F V)) := f g (b j)
  have ht : Function.Injective t := fun _ _ h => hf (b.ext (congrFun h))
  have h := (Nat.card_le_card_of_surjective q hq).trans (Nat.card_le_card_of_injective t ht)
  rwa [Nat.card_fun,Nat.card_fin] at h

theorem linear_small [Finite G] [Finite F] (f : G → V →ₗ[F] V)
    (hf : Function.Injective f) (q : G →* T) (hq : Function.Surjective q)
    (hv : Nat.card V ≤ 2 ^ ((Scales.mk d).r * a)) :
    Nat.card T ≤ (Scales.mk d).P ^ (a ^ 2) := by
  let _ := Module.Finite.of_finite (R := F) (M := V)
  have hr : Module.finrank F V ≤ (Scales.mk d).r * a := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    refine (Nat.pow_le_pow_left (Finite.one_lt_card (α := F)) _).trans ?_
    rwa [← Module.natCard_eq_pow_finrank]
  refine (linear_order f hf q hq).trans ((Nat.pow_le_pow_left hv _).trans
    ((Nat.pow_le_pow_right (by positivity) hr).trans ?_))
  rw [← pow_mul,← pow_two,mul_pow,Scales.P,← pow_mul]

theorem linear_root [Finite G] [Finite F] [Finite T] [Field E] [Finite E]
    (hd : EmbedsSym d T) (h : PowerScalars T E i) (hi : 0 < i) (hi' : i ≤ d)
    (f : G → V →ₗ[F] V) (hf : Function.Injective f) (q : G →* T)
    (hq : Function.Surjective q) (hv : Nat.card V ≤ Nat.card E ^ m) :
    Nat.card T ≤ (Scales.mk d).P ^ ((2*m) ^ 2) := by
  have hl : d ≤ 2 ^ (Scales.mk d).r :=
    (Nat.le_add_right d 2).trans (Nat.le_pow_clog (by decide) (d+2))
  have he := (hd.field_size h hi).trans (Nat.mul_le_mul (hi'.trans hl) hl)
  rw [← pow_two] at he
  apply linear_small f hf q hq
  rw [pow_mul,pow_mul]
  exact hv.trans (Nat.pow_le_pow_left he _)

end GI.Simple
