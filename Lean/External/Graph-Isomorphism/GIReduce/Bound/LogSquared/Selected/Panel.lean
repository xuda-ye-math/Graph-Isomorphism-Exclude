module

public import GIReduce.Bound.LogSquared.Selected.Room
public import GIReduce.Abelian.Preliminary.Quartic.Marks.Price.Width

@[expose] public section

/-!
# Both sides and the squared alphabet fit the common comparison budget
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Selected
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open Focused
universe v z

open Track GI.Faithful.Ordinary.Frame.Mixed
variable {d w u N e a t work calls : ℕ} {j : Internal d} {c : Rules}
    {R : Frame j} {Y : Mixed.State} (main : GI.CFSG) (path : Reaches R e Y)

open GI.Tables.Size
variable {G H Q : Type} [Group G] [Group H] [Group Q] {k s r : ℕ}
    {D : Window Q k (k*r)}
    (P : Panel D G) (B : Panel D H) (M : Numbered d (s+k*r) G)
    (L : Numbered d (s+k*r) H) (U : Numbered d s Q)

include main path in
theorem panel (hs : s ≤ Y.topDomain) (hk : k ≤ Y.mass)
    (hr : 2*(k*r) ≤ Y.mass * Boards.span d) :
    (P.paired B M L U).width^3 ≤ Early.degree j e := by
  have lo := room main path
  have hc := hk.trans lo.1
  have hn := padded main path hr
  have h16 := (Joined.ample j e).1
  have h₂ := (by decide : 2 ≤ 16).trans h16
  have h₁ := one ((by decide : 1 ≤ 16).trans h16)
  have hb := hs.trans lo.2
  have hl := plus h₂ (one hb) (one hn)
  have hm := plus h₂ hl hl
  have hg := ((M.product L).subgroup _ _ (P.listPairs_eq B M L U)).reduced_bound
  have hd := Nat.pow_le_pow_left hm 2
  rw [← pow_mul] at hd
  rw [Early.degree,Rows.lengthPower,pow_mul,pow_mul]
  apply Nat.pow_le_pow_left
  apply ((P.paired B M L U).diagonal 1 1).width_le
  · exact h16.trans (Nat.le_self_pow (by decide) _)
  · exact up h₂ (plus h₂ hm h₁) (by decide)
  · exact up h₂ (plus h₂ (one hb) h₁) (by decide)
  · exact up h₂ (plus h₂ (one hc) h₁) (by decide)
  · exact up h₂ (plus h₂ (mul (one hn) (one hn)) h₁) (by decide)
  · exact up h₂ (hg.trans hd) (by decide)
  exact up h₂ (U.reduced_bound.trans (Nat.pow_le_pow_left hb 2)) (by decide)

end GI.LogSquared.Wide.Selected
end
