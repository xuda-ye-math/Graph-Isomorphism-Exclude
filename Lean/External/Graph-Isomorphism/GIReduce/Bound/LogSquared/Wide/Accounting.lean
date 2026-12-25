module

public import GIReduce.Bound.LogSquared.Wide.Install
public import GIReduce.Bound.LogSquared.Affine.RawBound

@[expose] public section

/-!
# The two local prices in a common size parameter

The number of packets depends only on the mass and the number
issued by the pending services. Local preparation may spend a
larger allowance, charged separately once per structural node.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Track
variable {R : Frame j} {e : ℕ} {v : Internal d}
variable {y : Ticket R e} {H : Frame v}
open GI.Tables
namespace Cost
variable {N n t q fee work extra : ℕ}

theorem setup (hn : 16 ≤ N) (hd : d ≤ N) (hv : v.measure ≤ N) (hf : fee ≤ N) :
    Pieces.setupCost v fee ≤ N^(15*640+1) := by
  have h2 := (by decide : 2 ≤ 16).trans hn
  have ht := v.degree_le_measure.trans hv
  have hx : (2*v.degree+2)^5 ≤ N^15 := by
    have h := Size.plus h2 (Size.mul (Size.one h2) (Size.one ht)) (Size.one h2)
    exact (Nat.pow_le_pow_left h 5).trans_eq (pow_mul N 3 5).symm
  have h₁ := (by decide : 17 ≤ 16^2).trans (Nat.pow_le_pow_left hn 2)
  have h₂ := Affine.Raw.price_bound hn hd hv
  have hy := Nat.le_self_pow (by decide : 15 ≠ 0) N
  have h₃ := Affine.Raw.price_bound (hn.trans hy) (hd.trans hy) hx
  rw [← pow_mul] at h₃
  exact Size.add h2 (Size.up h2 (Size.plus h2 (Size.mul h₁ (Size.one hf)) h₂)
    (by decide)) h₃

theorem visits (hn : 2 ≤ N) (hm : n ≤ N^t) :
    7+6*n ≤ N^(max 3 (3+t)+1) :=
  Size.plus hn ((by decide : 7 ≤ 2^3).trans (Nat.pow_le_pow_left hn 3))
    (Size.mul ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left hn 3)) hm)

theorem fragment (hn : 16 ≤ N) (hf : fee ≤ N) (hw : work ≤ N) (hr : extra ≤ N) :
    widthWork fee work extra ≤ N^4 := by
  have h2 := (by decide : 2 ≤ 16).trans hn
  exact Size.plus h2 (Size.plus h2 (Size.mul (Size.one (by omega)) (Size.one hf)) (Size.one hw))
    (Size.mul (Size.one h2) (Size.one hr))

set_option exponentiation.threshold 10000 in
theorem ordinary (hn : 16 ≤ N) (hd : d ≤ N) (hv : v.measure ≤ N) (hf : fee ≤ N)
    (hw : work ≤ N) (hr : extra ≤ N) (hm : n ≤ N) :
    Pieces.setupCost v fee + (7+6*n)*widthWork fee work extra ≤ N^(15*640+2) := by
  have h2 := (by decide : 2 ≤ 16).trans hn
  exact Size.add h2 (setup hn hd hv hf)
    (Size.up h2 (Size.mul (visits h2 (Size.one hm)) (fragment hn hf hw hr)) (by decide))

end Cost
end Track
end GI.LogSquared.Wide
end
