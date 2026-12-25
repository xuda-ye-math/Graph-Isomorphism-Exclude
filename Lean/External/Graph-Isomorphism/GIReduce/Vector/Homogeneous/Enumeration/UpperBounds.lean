module

public import GIReduce.Vector.Homogeneous.Enumeration.Upper
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Upper.Bounds

@[expose] public section

/-!
# Size of the padded restriction

The old area controls both the number of clusters and the bisection
width. Doubling the number of clusters squares the area at most. Even
when the class label of the cover is larger than the visible degree,
the added points therefore fit a fixed polynomial in the same scale.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed GI.Tables.Fixed.Radical GI.Bound

variable {G H : Type} [Group G] [Group H] {d k l s n a W : ℕ}
    {x : ImageTask d l} {R : Numbered k s G} {r : Rates} {t : Tables.Input G}
    (D : Projection k s x.b H x.P) (S : Scope R H)
    (hd : 5 ≤ d) (z : Done x a)
    (τ : RightAction H (Fin n)) (hb : z.base.group.comap D.project ≤ τ.toPerm.ker)
    (i : Fin n) (hN : x.N ≤ t.measure R)
    (hW : (Prefix.majorant r a).eval (Scales.mk d).P (t.measure R) ≤ W)

include hN hW

theorem area (hn : n ≤ t.measure R ^ 4) :
    allowance (marks D hd z τ hb i).m (localWidth n (narrow d a)) ≤ W := by
  have hm : (marks D hd z τ hb i).m ≤ 26 * Nat.clog 2 (t.measure R) + 1 := by
    have h := z.toState.width_uniform
    exact (Combine.clusters hd _ _ _ z.columns).trans
      ((show 2 * (z.columns.map Column.count).sum + 1 ≤ 26 * Nat.clog 2 x.b + 1 by omega).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (x.rows.trans hN))) _))
  exact (Radical.area (t.min_measure R) hn hm (Radical.narrow_le (d := d) (a := a))).trans
    (Upper.bounds (t.min_measure R) hW).2

theorem degree :
    (marks D hd z τ hb i).n ≤ W := by
  have hm := (Combine.degree hd (D.descendRows τ hb) (D.descend_ker τ hb) i z.columns).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ z.toState.width_uniform) _)
  exact hm.trans ((Radical.points (t.min_measure R) (x.rows.trans hN)).trans
    (Upper.bounds (t.min_measure R) hW).1)

theorem labels (hsmall : k ≤ d + s) (scale : Label.Scale R r t W)
    (hg : S.gens.length ≤ s ^ 2) (hn : n ≤ t.measure R ^ 4) :
    let A := marks D hd z τ hb i
    let u := localWidth n (narrow d a)
    let v := Padding.tags k u
    Label.Orbit.basis S r t (A.n + Padding.extra v A.m) n *
      allowance (A.m + A.m) u ≤ W ^ 8 := by
  let A := marks D hd z τ hb i
  let u := localWidth n (narrow d a)
  have hp : d + 2 ≤ W := by
    have h := (Upper.bounds (t.min_measure R) hW).1
    apply (Scales.mk d).degree_le_P.trans
    apply le_trans _ h
    rw [Radical.auxiliaryCap,Monomial.eval]
    exact (Nat.le_self_pow (show GI.Simple.sparseExponent a 0 ≠ 0 by
      unfold GI.Simple.sparseExponent; omega) (Scales.mk d).P).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have hm : A.n ≤ W := degree D hd z τ hb i hN hW
  have ha : allowance A.m u ≤ W := area D hd z τ hb i hN hW hn
  have hu : u + 1 ≤ W := (Binary.succ_le_pow _).trans (allowance_local.trans ha)
  have hs := scale.degree
  have h₂ := scale.two
  have hlow := scale.lower
  have hdouble := Size.add h₂ (Size.one (le_refl W)) (Size.one (le_refl W))
  have hv : Padding.tags k u + 1 ≤ W ^ 2 := (show max k u + 1 ≤ W + W by omega).trans hdouble
  have hj : A.m ≤ W := A.layer.parent_count.trans hm
  have hz : A.n + Padding.extra (Padding.tags k u) A.m ≤ W ^ 5 :=
    Size.plus h₂ (Size.one hm) (Size.mul hv ((Nat.add_le_add hj hj).trans hdouble))
  have hl : allowance (A.m + A.m) u ≤ W ^ 2 := by
    apply le_trans _ (Nat.pow_le_pow_left ha 2)
    rw [allowance,allowance,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw : W ≤ W ^ 5 := Nat.le_self_pow (by decide) _
  have h₁ := hlow.trans hw
  have h₂' := scale.packet.trans hw
  have h₃ := scale.operation.trans hw
  have h₄ := Size.up h₂ scale.sq (by decide : 2 ≤ 5)
  have h₅ := Size.up h₂ (hn.trans (Nat.pow_le_pow_left scale.packet _)) (by decide : 4 ≤ 5)
  have h₆ := hg.trans h₄
  have hb' : Label.Orbit.basis S r t (A.n + Padding.extra (Padding.tags k u) A.m) n ≤ W ^ 6 := by
    apply le_trans _ (Size.mul (Size.one (by omega : 10 ≤ W)) (le_refl (W ^ 5)))
    unfold Label.Orbit.basis
    omega
  exact Size.mul hb' hl

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
