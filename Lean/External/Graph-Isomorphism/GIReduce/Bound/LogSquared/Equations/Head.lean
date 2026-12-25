module

public import GIReduce.Bound.LogSquared.Equations.Divide

@[expose] public section

/-!
# Compatible comparisons with a faithful top and empty local action
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open Focused GI.Faithful.Linked
variable {G : Type} [Group G] {s N : ℕ}

def head (T : Numbered d s G) (a : ℕ) : Input.MovingRows.Fit T a G where
  split := {
    b := s
    t := 0
    top := T.action
    localAction := 1
    joint := fun _ _ h => T.injective (congrArg Prod.fst h)
    top_le := le_rfl
    local_le := Nat.zero_le _ }
  small := Nat.zero_le _
  bound := by
    let : Finite G := Finite.of_injective T.action T.injective
    exact Nat.clog_mono_right _ (Nat.card_le_card_of_surjective _ T.action.rangeRestrict_surjective)

variable (main : GI.CFSG) (y : Track.Ticket R e) (U : Early.Space R c w u N e)
    (T : Numbered d s G) (hl : Nat.clog 2 (Nat.card G) ≤ y.frame.topLog)

include main U hl in
omit [Group G] in
theorem headCapacity : Capacity R c w u N (Early.letters R) G where
  width := U.width
  square := U.square
  bits := U.bits
  cap := U.cap
  base := U.base
  top := hl.trans ((Early.ambient main y).trans (Nat.mul_le_mul_left _ U.reserve.ambient))
  index h := by
    have hh := Early.top main y
    rw [h,Nat.zero_add] at hh
    exact hl.trans (hh.trans
      (Nat.pow_le_pow_right (by unfold CurrentTop.parameter; omega) U.reserve.index))

include main U hl in
def headMatch (P : TablesAt R c w u N work calls) (x : Tables.Input G)
    (hx : x.measure T ≤ N) : Match R c w u work calls s x :=
  P (head T (Early.letters R)).split x hx
    ((headCapacity main y U hl).fits (head T (Early.letters R)) x hx)


end GI.LogSquared.Wide.Equations
end
