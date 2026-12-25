module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Upper.Copies
public import GIReduce.Table.Fixed.Prefix.Scale
public import GIReduce.Table.Label.InducedPrice

@[expose] public section

/-!
# Label bounds at the true class degree

The scale for the radical image uses d even if the permutation
presentation has class parameter k. The extra tags cost at most
a quadratic factor in this scale when k is bounded by d + s.
They do not enlarge the allowance for enumerating permutations.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Upper

open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed GI.Tables.Fixed.Quartic GI.Bound

variable {G H : Type} [Group G] [Group H] {d k l s n a N W : ℕ}
    {x : ImageTask d l} {R : Numbered k s G} {r : Rates} {t : Tables.Input G}

theorem bounds (hn : 16 ≤ N)
    (hW : (Prefix.majorant r a).eval (Scales.mk d).P N ≤ W) :
    (Radical.auxiliaryCap a).eval (Scales.mk d).P (Nat.clog 2 N + 1) ≤ W ∧
    (Radical.areaCap a).eval (Scales.mk d).P N ≤ W := by
  have hp := (Scales.mk d).P_pos
  have h₂ : 2 ≤ N := by omega
  have h : N ≤ 2 ^ (N - 1) := le_trans (by omega) (Binary.succ_le_pow _)
  have hl := Nat.clog_le_of_le_pow h
  have ha := (Radical.auxiliaryCap a).mono_size (Scales.mk d).P (by omega :
    Nat.clog 2 N + 1 ≤ N)
  have hm := Monomial.plus_eval (Radical.areaCap a) (Radical.markPrice r a) hp h₂
  have hu := Monomial.plus_eval (Radical.auxiliaryCap a)
    ((Radical.areaCap a).plus (Radical.markPrice r a)) hp h₂
  have hv := Monomial.plus_eval (PrimitiveCost.scale r 0)
    ((Radical.auxiliaryCap a).plus ((Radical.areaCap a).plus (Radical.markPrice r a))) hp h₂
  have hz := hu.trans ((Nat.le_add_left _ _).trans (hv.trans hW))
  exact ⟨ha.trans ((Nat.le_add_right _ _).trans hz),
    (Nat.le_add_right _ _).trans (hm.trans ((Nat.le_add_left _ _).trans hz))⟩

variable (hd : 5 ≤ d) (z : Radical.Done x (exponent d))
    (hN : x.N ≤ t.measure R)
    (hW : (Prefix.majorant r (exponent d)).eval (Scales.mk d).P (t.measure R) ≤ W)

include hN hW

theorem area : allowance (Labels.marks hd z).m (width d) ≤ W := by
  have hm := (Labels.clusters hd z).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (x.rows.trans hN))) _)
  have hn := t.min_measure R
  have h := Radical.area hn (show 1 ≤ t.measure R ^ 4 from Nat.one_le_pow _ _ (by omega))
    hm (Radical.narrow_le (d := d) (a := exponent d))
  apply le_trans _ (h.trans (bounds hn hW).2)
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (le_max_left _ _)) _)

theorem degree (hsmall : k ≤ d + s) (scale : Label.Scale R r t W) :
    (max k (width d) + 1) * (Labels.marks hd z).n ≤ W ^ 3 := by
  have hm := (Labels.degree hd z).trans ((Radical.points (t.min_measure R) (x.rows.trans hN)).trans
    (bounds (t.min_measure R) hW).1)
  have hw : width d + 1 ≤ W :=
    (Binary.succ_le_pow _).trans (allowance_local.trans (area hd z hN hW))
  have hs := scale.degree
  have hd' := width_lower hd
  have hu : max k (width d) + 1 ≤ W ^ 2 :=
    le_trans (by omega : max k (width d) + 1 ≤ W + W)
      (Size.add scale.two (Size.one le_rfl) (Size.one le_rfl))
  exact Size.mul hu (Size.one hm)

theorem labels (S : Scope R H) (hsmall : k ≤ d + s)
    (scale : Label.Scale R r t W) (hg : S.gens.length ≤ s ^ 2) (hn : n ≤ t.measure R ^ 4) :
    Label.Orbit.basis S r t ((max k (width d) + 1) * (Labels.marks hd z).n) n *
      allowance (Labels.marks hd z).m (width d) ≤ W ^ 6 := by
  have hl := scale.lower
  have hw : W ≤ W ^ 4 := Nat.le_self_pow (by decide) _
  have h₁ := hl.trans hw
  have h₂ := scale.packet.trans hw
  have h₃ := scale.operation.trans hw
  have h₄ := Size.up scale.two scale.sq (by decide : 2 ≤ 4)
  have h₅ := hn.trans (Nat.pow_le_pow_left scale.packet _)
  have h₆ := Size.up scale.two (degree hd z hN hW hsmall scale) (by decide : 3 ≤ 4)
  have h₇ := hg.trans h₄
  have hb : Label.Orbit.basis S r t ((max k (width d) + 1) * (Labels.marks hd z).n) n ≤ W ^ 5 := by
    apply le_trans _ (Size.mul (Size.one (by omega : 10 ≤ W)) (le_refl (W ^ 4)))
    unfold Label.Orbit.basis
    omega
  exact Size.mul hb (Size.one (area hd z hN hW))

end GI.Vector.Homogeneous.Terminal.Row.Upper
