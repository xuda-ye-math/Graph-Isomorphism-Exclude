module

public import GIReduce.Bound.LogSquared.Labels.Measure
public import GIReduce.Bound.LogSquared.Labels.Area
public import GIReduce.Table.Fixed.Joint.Scale

@[expose] public section

/-!
# Polynomial basis bound for the joint label algorithm

Keep the exponent of the label expansion in the bound. This avoids
charging a power of the old order parameter per query.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

open GI.Tables.Fixed GI.Tables.Fixed.Joint
variable {H : Type} [Group H] (D : Scope R H) (x : Job s H)
    (z : (Joint.Section.ofJob D x).Labels)
    (h : SplitFrame.Fits S F c w u N (Wide.width d w)) (hz : z.n ≤ N)

def basisPower (r : Rates) := Joint.Cost.exponent r + 1 + Joint.exponent

include h hz in
theorem basis (r : Rates) {W : ℕ} (hw : N ≤ W) (hn : x.n ≤ W^4)
    (ha : Label.allowance z.m z.width ≤ W^Joint.exponent) :
    z.basis ((Builder.aligned x).nested D) r ≤ W^basisPower r := by
  let b := W
  let u := b ^ Joint.Cost.exponent r
  have h₂ := (by decide : 2 ≤ 16).trans (h.min.trans hw)
  have hsmall : b ≤ u := Nat.le_self_pow (by have := Joint.Cost.exponent_le r; omega) _
  have hh : 16 ≤ b := h.min.trans hw
  have hm := (local_size S D x z h hz).trans (Nat.pow_le_pow_left hw _)
  have h₁ : 16 ≤ u := hh.trans hsmall
  have h₂' : z.localInput.measure (addAuxiliary R z.extra) ≤ u :=
    Size.up h₂ hm (Joint.Cost.exponent_le r)
  have h₃ : z.localInput.measure (addAuxiliary R z.extra) ^ (Joint.internal r).operation ≤ u := by
    apply le_trans (Nat.pow_le_pow_left hm _)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by change 56 * r.operation ≤ 56 * (r.operation + 1); omega)
  have h₄ : (s + z.n) ^ 2 ≤ u := by
    have hs := Nat.pow_le_pow_left ((Nat.le_succ _).trans ((total S D x z h hz).trans (Nat.pow_le_pow_left hw _))) 2
    rw [← Nat.pow_mul] at hs
    exact Size.up h₂ hs (by have := Joint.Cost.exponent_le r; omega)
  have h₅ : z.n ≤ u := hz.trans (hw.trans hsmall)
  have h₆ : (z.scope ((Builder.aligned x).nested D)).gens.length ≤ u :=
    (Extension.length _ _).le.trans
      (Size.up h₂ ((extension S D x h).trans (Nat.pow_le_pow_left hw _)) (by have := Joint.Cost.exponent_le r; omega))
  have h₇ : (Joint.Section.ofJob D x).degree ≤ u :=
    Size.up h₂ ((x.p.count_le x.a).trans hn)
      (by have := Joint.Cost.exponent_le r; omega)
  apply Size.mul _ (ha)
  apply le_trans _ (Size.mul (le_refl (b ^ Joint.Cost.exponent r)) (Size.one (show 10 ≤ b by omega)))
  unfold Label.Orbit.basis
  change 16 + z.localInput.measure (addAuxiliary R z.extra) +
      z.localInput.measure (addAuxiliary R z.extra) ^ (Joint.internal r).operation + (s + z.n) ^ 2 + z.n + _ + (s + z.n) ^ 2 + (s + z.n) ^ 2 +
      (Joint.Section.ofJob D x).degree + (Joint.Section.ofJob D x).degree ≤ u * 10
  omega

end GI.LogSquared.Wide.Labels
end
