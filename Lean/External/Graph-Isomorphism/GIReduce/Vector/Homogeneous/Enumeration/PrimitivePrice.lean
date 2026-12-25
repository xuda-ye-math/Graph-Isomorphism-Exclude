module

public import GIReduce.Vector.Homogeneous.Enumeration.Primitive

@[expose] public section

/-!
# Pricing primitive matching with a fixed family exponent

Both the descent into the radical and the padded action above it run
at the visible degree. The envelope pays for all traces, using one
fixed exponent independent of the original presentation.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Faithful GI.Bound GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {d N N' : ℕ}

private theorem le_scale (r : Rates) (a : ℕ) (hN : 16 ≤ N)
    (p : Monomial) (hp : p.param ≤ (PrimitiveCost.scale r a).param)
    (hs : p.size ≤ (PrimitiveCost.scale r a).size) :
    p.eval (Scales.mk d).P N ≤ (PrimitiveCost.scale r a).eval (Scales.mk d).P N := by
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Scales.mk d).P_pos hp)
    (Nat.pow_le_pow_right (by omega) hs)

private theorem work_le (r : Rates) (a : ℕ) (hN : 16 ≤ N) :
    r.localPrice.work.eval (Scales.mk d).P N ≤
      (PrimitiveCost.scale r a).eval (Scales.mk d).P N :=
  le_scale r a hN _ (by simp only [PrimitiveCost.scale]; omega)
    (by simp only [PrimitiveCost.scale]; omega)


namespace Tariff

def scale (r : Rates) (a : ℕ) := Power.scale (Prefix.rates (Prefix.baseRates r a) a) 13
def weight (r : Rates) (a : ℕ) := (scale r a).param + (scale r a).size + 1
def budget (r : Rates) (a d N : ℕ) := amount d (weight r a) N

variable (r : Rates) (a : ℕ) (hN : 16 ≤ N) (hn : 16 ≤ N')
    (hc : N' ≤ (Power.polynomial 13).eval (Scales.mk d).P N)

include hN in
theorem bound : (scale r a).eval (Scales.mk d).P N ≤ budget r a d N := by
  rw [budget,amount,Monomial.eval,Nat.mul_pow]
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (Scales.mk d).P_pos (by unfold weight; omega)
  exact Nat.pow_le_pow_right (by omega) (by unfold weight; omega)

include hN hc in
theorem inner : (PrimitiveCost.scale (Prefix.rates (Prefix.baseRates r a) a) 0).eval
    (Scales.mk d).P N' ≤ budget r a d N := by
  have h := bound (d := d) r a hN
  rw [scale,Power.scale,Monomial.substitute_eval] at h
  exact ((PrimitiveCost.scale (Prefix.rates (Prefix.baseRates r a) a) 0).mono_size _ hc).trans h

include hN hn hc in
theorem covers :
    let u := Prefix.baseRates r a
    (Prefix.majorant u a).eval (Scales.mk d).P N' ≤ budget r a d N ∧
    u.localPrice.work.eval (Scales.mk d).P N' ≤ budget r a d N ∧
    N' ≤ budget r a d N ∧ N' ^ u.operation ≤ budget r a d N := by
  let u := Prefix.baseRates r a
  have hw := (work_le (Prefix.rates (Prefix.baseRates r a) a) 0 hn).trans (inner r a hN hc)
  have he := (Monomial.plus_eval u.localPrice.work (Prefix.fee u a)
    (Scales.mk d).P_pos (show 2 ≤ N' by omega)).trans hw
  rw [Prefix.fee,PrimitiveCost.power_eval] at he
  have small (i : ℕ) (hi : i ≤ (PrimitiveCost.scale (Prefix.rates (Prefix.baseRates r a) a) 0).size) :
      N' ^ i ≤ budget r a d N := by
    have h := le_scale (d := d) (Prefix.rates (Prefix.baseRates r a) a) 0 hn ⟨0,i⟩ (Nat.zero_le _) hi
    simp only [Monomial.eval,Nat.pow_zero,Nat.one_mul] at h
    exact h.trans (inner r a hN hc)
  exact ⟨(Nat.le_self_pow (by decide : 20 ≠ 0) _).trans ((Nat.le_add_left _ _).trans he),
    (Nat.le_add_right _ _).trans he,
    (Nat.le_self_pow (by decide : 1 ≠ 0) _).trans (small 1 (by simp only [PrimitiveCost.scale]; omega)),
    small u.operation (by
      change (Prefix.rates (Prefix.baseRates r a) a).operation ≤ _
      simp only [PrimitiveCost.scale]
      omega)⟩

end Tariff

section

variable {G H L : Type} [Group G] [Group H] [Group L] {d k s a : ℕ}
    {R : Numbered k s G} {μ : G →* L}
    (r : Rates) (hd : 5 ≤ d) (aut : GI.Simple.ExceptionalAut.{0} d a) (S : Scope R H) (t : Tables.Input G)
    (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b)

def primitivePower (r : Rates) (a : ℕ) := Tariff.weight r a * 1465

variable (f : Replies R (internalRates r a) t) (hsmall : k ≤ d + s)
    (hl : S.gens.length ≤ s ^ 2) (hc : SmallCells s c)

set_option exponentiation.threshold 2048 in
include hsmall hl hc in
theorem primitive_cost :
    let w := amount d (primitivePower r a) (t.measure R)
    Query.Within (fun q => q.val.measure R) f (primitive r hd aut S t hk x c) ⟨w,w,w⟩ := by
  let R' := Power.presentation R t 13
  let S' := Power.scope S t 13
  let f' := Power.induced R (Prefix.baseRates r a) t 13 (Power.size R t 13) f
  let y := x.task S
  let P := prepare r hd aut y
  let V := Tariff.budget r a d (t.measure R)
  have hN : t.measure R ≤ t.measure R' := Power.original R t 13
  have hpoly : t.measure R' ≤ (Power.polynomial 13).eval (Scales.mk d).P (t.measure R) := by
    simpa only [Power.polynomial,GI.Bound.Monomial.eval,Nat.pow_zero,Nat.one_mul]
      using Power.size R t 13
  obtain ⟨hW,hw,hsize,hop⟩ := Tariff.covers r a (t.min_measure R) (t.min_measure R') hpoly
  have h₂ : 2 ≤ V := (by decide : 2 ≤ 16).trans ((t.min_measure R').trans hsize)
  have hu : Metered t f' (V ^ 24) 0 1
      (upper (x := y) (x.projection S) S' (Prefix.baseRates r a) t hd hk aut P.z) :=
    upper_metered (x := y) (x.projection S) S' (Prefix.baseRates r a) t hd hk aut P.z f' hsmall hN hl
      hW hsize hop
  have hb : x.b ≤ t.measure R' := x.rows.trans hN
  have hh : Nat.card P.z.base.group ≤ t.measure R' ^ 4 :=
    P.z.toState.small_uniform.trans (Power.fourth R t 13 (Nat.pow_le_pow_left x.rows 14))
  have hw₁ := Nat.le_self_pow (by decide : 24 ≠ 0) V
  have hv := chain_within (x := y) (x.projection S) S' (Prefix.baseRates r a) t hd hk aut P.z P.path f'
    (hsize.trans hw₁) (hop.trans hw₁) hh hb hu x.action (x.fixed S) c
    (by have := x.large; omega) (hb.trans (Nat.le_self_pow (by decide) _)) hc
  have hq := Power.resize_within R (Prefix.baseRates r a) t 13 (Power.size R t 13)
    (traversal r hd aut S t hk x c P) f (Power.question_mono R _) hv
  have hprice : P.price ≤ V := (prepare_priced r hd aut y).trans
    (((Prefix.baseRates r a).localPrice.work.mono_size _ hN).trans hw)
  have scale : Label.Scale R r t V :=
    ⟨hN.trans hsize,(Nat.pow_le_pow_left hN r.operation).trans hop⟩
  have hsetup : setup r S t x P ≤ V ^ 16 :=
    Size.plus h₂ (Size.plus h₂ (Size.one hprice) (scale.fee 13))
      (Size.mul (Nat.pow_le_pow_left hsize 2) (Size.one scale.operation))
  have he : amount d (primitivePower r a) (t.measure R) = V ^ 1465 :=
    Nat.pow_mul _ _ _
  rw [← Nat.pow_mul,← Nat.pow_mul] at hq
  dsimp only
  rw [he]
  exact Charges.raise (Charges.charge _ hq) (Size.plus h₂ hsetup le_rfl)
    (Size.up h₂ le_rfl (by decide)) (Size.up h₂ le_rfl (by decide))

def service : Service d (internalRates r a) (primitivePower r a) (primitivePower r a) where
  solve S t hk x c := primitive r hd aut S t hk x c
  safe S t hk x c := primitive_safe r hd aut S t hk x c
  exact S t hk x c := primitive_exact r hd aut S t hk x c
  compact S t hk x c := primitive_compact r hd aut S t hk x c
  cost S t hk x c := primitive_cost r hd aut S t hk x c


end

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
