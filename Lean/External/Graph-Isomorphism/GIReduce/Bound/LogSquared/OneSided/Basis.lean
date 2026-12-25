module

public import GIReduce.Bound.LogSquared.OneSided.Measure

@[expose] public section

/-!
# Charging the comparison basis without a faithful quotient action
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
open GI.Tables.Fixed.Joint GI.Faithful.Ordinary.Table.Local
variable (D : Scope R H) (x : Job s H) (z : (Joint.Section.ofJob D x).Labels)
    (h : Envelope R d N) (hz : z.n ≤ N)

include h hz in
theorem basis (r : Rates) {W : ℕ} (hw : N ≤ W) (hn : x.n ≤ W^4)
    (ha : Label.allowance z.m z.width ≤ W^Joint.exponent) :
    z.basis ((Builder.aligned x).nested D) r ≤ W^Labels.basisPower r := by
  let b := W
  let u := b ^ Joint.Cost.exponent r
  have h₂ := (by decide : 2 ≤ 16).trans (h.min.trans hw)
  have hsmall : b ≤ u := Nat.le_self_pow (by have := Joint.Cost.exponent_le r; omega) _
  have hh : 16 ≤ b := h.min.trans hw
  have hm := (local_size D x z h hz).trans (Nat.pow_le_pow_left hw _)
  have h₁ : 16 ≤ u := hh.trans hsmall
  have h₂' : z.localInput.measure (addAuxiliary R z.extra) ≤ u :=
    Size.up h₂ hm (Joint.Cost.exponent_le r)
  have h₃ : z.localInput.measure (addAuxiliary R z.extra) ^ (Joint.internal r).operation ≤ u := by
    apply le_trans (Nat.pow_le_pow_left hm _)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by change 56 * r.operation ≤ 56 * (r.operation + 1); omega)
  have h₄ : (s + z.n) ^ 2 ≤ u := by
    have hs := Nat.pow_le_pow_left ((Nat.le_succ _).trans ((total D x z h hz).trans (Nat.pow_le_pow_left hw _))) 2
    rw [← Nat.pow_mul] at hs
    exact Size.up h₂ hs (by have := Joint.Cost.exponent_le r; omega)
  have h₅ : z.n ≤ u := hz.trans (hw.trans hsmall)
  have h₆ : (z.scope ((Builder.aligned x).nested D)).gens.length ≤ u :=
    (Extension.length _ _).le.trans
      (Size.up h₂ ((extension D x h).trans (Nat.pow_le_pow_left hw _)) (by have := Joint.Cost.exponent_le r; omega))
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

end GI.LogSquared.Wide.OneSided
end
