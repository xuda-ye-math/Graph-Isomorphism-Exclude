module

public import GIReduce.Bound.LogSquared.Affine.Walk

@[expose] public section

/-!
# Compiling the affine reduction

The size and the origin are carried unchanged into all leaves.
The dimension of the input pays for the number of cuts.
-/

set_option autoImplicit false
noncomputable section
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.Faithful.Inflated
open GI.LogSquaredBudget (product sum constant)
variable {d k a b : ℕ} (A : Irreducible d k) (ha : Priced A a b)

def compile : Chief.Transport d k where
  run := by
    intro s p _ P _ _ N x h u
    if hn : 0 < N.dimension then
      let r := walk A ha x (Frame.Envelope.initial h) u hn
      exact (r.reply,r.charge)
    else
      have ht := mt N.dimension_pos_iff.mpr hn
      let _ : Subsingleton N.V := not_nontrivial_iff_subsingleton.mp ht
      exact (x.constant (fun _ => Subsingleton.elim _ _),0)

theorem tariff : Chief.Tariff (compile A ha) (40+a) (8+(80+b+1)) := by
  intro s p _ P _ _ N x h u
  simp only [compile]
  split
  next hn =>
    let v := Frame.Envelope.initial h
    let r := walk A ha x v u hn
    have hd : N.dimension ≤ (s+2)^6 := N.dimension_le_width.trans
      (v.width.trans (Nat.pow_le_pow_left (Nat.le_add_right s 2) _))
    have hm := product (constant 2 s d) (hd.trans (Exact.ordinary s d 6))
    have hf := sum (le_refl (LogSquaredBudget 40 80 s d)) (le_refl (LogSquaredBudget a b s d))
    have ht := product hm hf
    rw [Nat.zero_add] at ht
    exact ((Nat.le_add_right _ _).trans r.paid).trans ht
  exact Nat.zero_le _

end GI.LogSquared.Affine
