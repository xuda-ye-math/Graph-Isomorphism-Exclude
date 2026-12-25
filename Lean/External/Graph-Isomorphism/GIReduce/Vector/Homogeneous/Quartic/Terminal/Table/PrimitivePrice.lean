module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Primitive
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Tariff
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Upper.Result

@[expose] public section

/-!
# Uniform cost of a primitive solve

The expensive scale depends on the degree of the visible image. Padding
only increases the exponent of the original table record. One fixed
power covers all three components of the raw trace estimate.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G H L : Type} [Group G] [Group H] [Group L] {d k s : ℕ}
    {R : Numbered k s G} {μ : G →* L}
    (r : Rates) (hd : 5 ≤ d) (S : Scope R H) (t : Tables.Input G)
    (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b)

def primitivePower (r : Rates) := Tariff.weight r * 733

variable (f : Replies R (internalRates r d) t) (hsmall : k ≤ d + s)
    (hl : S.gens.length ≤ s ^ 2) (hc : SmallCells s c)

set_option exponentiation.threshold 1024 in
include hsmall hl hc in
theorem primitive_cost :
    let w := amount d (primitivePower r) (t.measure R)
    Query.Within (fun q => q.val.measure R) f (primitive r hd S t hk x c) ⟨w,w,w⟩ := by
  let R' := Power.presentation R t 13
  let S' := Power.scope S t 13
  let f' := Power.induced R (baseRates r d) t 13 (Power.size R t 13) f
  let y := x.task S
  let P := prepare r y
  let V := Tariff.budget r d (t.measure R)
  have hN : t.measure R ≤ t.measure R' := Power.original R t 13
  have hpoly : t.measure R' ≤ (Power.polynomial 13).eval (Scales.mk d).P (t.measure R) := by
    simpa only [Power.polynomial,GI.Bound.Monomial.eval,Nat.pow_zero,Nat.one_mul]
      using Power.size R t 13
  obtain ⟨hW,hw,hsize,hop⟩ := Tariff.covers r hd (t.min_measure R) (t.min_measure R') hpoly
  have h₂ : 2 ≤ V := (by decide : 2 ≤ 16).trans ((t.min_measure R').trans hsize)
  have hu : Metered t f' (V ^ 12) 0 1
      (upper (x := y) (x.projection S) S' (baseRates r d) t hd hk P.z) :=
    upper_metered (x := y) (x.projection S) S' (baseRates r d) t hd hk P.z f' hsmall hN hl
      hW hsize hop
  have hb : x.b ≤ t.measure R' := x.rows.trans hN
  have hh : Nat.card P.z.base.group ≤ t.measure R' ^ 4 :=
    P.z.toState.small_uniform.trans (Power.fourth R t 13 (Nat.pow_le_pow_left x.rows 14))
  have hw₁ := Nat.le_self_pow (by decide : 12 ≠ 0) V
  have hv := chain_within (x := y) (x.projection S) S' (baseRates r d) t hd hk P.z P.path f'
    (hsize.trans hw₁) (hop.trans hw₁) hh hb hu x.action (x.fixed S) c
    (by have := x.large; omega) (hb.trans (Nat.le_self_pow (by decide) _)) hc
  have hq := Power.resize_within R (baseRates r d) t 13 (Power.size R t 13)
    (traversal r hd S t hk x c P) f (Power.question_mono R _) hv
  have hprice : P.price ≤ V := (prepare_priced r y hd).trans
    (((baseRates r d).localPrice.work.mono_size _ hN).trans hw)
  have scale : Label.Scale R r t V :=
    ⟨hN.trans hsize,(Nat.pow_le_pow_left hN r.operation).trans hop⟩
  have hsetup : setup r S t x P ≤ V ^ 16 :=
    Size.plus h₂ (Size.plus h₂ (Size.one hprice) (scale.fee 13))
      (Size.mul (Nat.pow_le_pow_left hsize 2) (Size.one scale.operation))
  have he : amount d (primitivePower r) (t.measure R) = V ^ 733 :=
    Nat.pow_mul _ _ _
  rw [← Nat.pow_mul,← Nat.pow_mul] at hq
  dsimp only
  rw [he]
  exact Charges.raise (Charges.charge _ hq) (Size.plus h₂ hsetup le_rfl)
    (Size.up h₂ le_rfl (by decide)) (Size.up h₂ le_rfl (by decide))

def service : Service d (internalRates r d) (primitivePower r) (primitivePower r) where
  solve S t hk x c := primitive r hd S t hk x c
  ordinary S t hk x c := primitive_ordinary r hd S t hk x c
  safe S t hk x c := primitive_safe r hd S t hk x c
  exact S t hk x c := primitive_exact r hd S t hk x c
  compact S t hk x c := primitive_compact r hd S t hk x c
  cost S t hk x c := primitive_cost r hd S t hk x c

end GI.Vector.Homogeneous.Terminal.Row
