module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Stage

@[expose] public section

/-!
# Charging a solvable prefix at the row image scale

The number of labels at a step equals the order of its factor in the
image. Widths multiply through a join, so the total coefficient is
bounded by the fourth power of the index of the bottom group in the
top group. These bounds hold for every reply function.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.ChiefStep

variable {G H : Type} [Group G] [Group H] {d s k l W i a n : ℕ}
    {x : ImageTask d l} {R : Numbered k s G} {r : Rates}
    (D : Projection k s x.b H x.P) (S : Scope R H) (t : Tables.Input G) (hk : 1 ≤ k)
    {B U : Node x} (T : Prefix B U) (hu : Group.IsSolvable U.group)
    (next : At D R r t U) (f : Replies R r t)

theorem lower_metered (scale : Label.Scale R r t W)
    (hsize : Nat.card U.group ≤ t.measure R ^ 4)
    (h : Metered t f W i a next) (ha : 1 ≤ a) :
    Metered t f W (i + (U.rank - B.rank)) (B.width U ^ 4 * a)
      (lower D S t hk T hu next) := by
  induction T generalizing i a with
  | @one B U he =>
    let A := D.factor (B.factor U he)
    let := A.membership S
    let := (Pull.abelian D.project D.onto).mpr (B.chief_abelian U he hu)
    have hw : (A.lifts S).reps.length = B.width U := by
      rw [A.count S, Pull.order D.project D.onto, B.width_exact U he.strict.le]
    have hm := hw.le.trans ((B.width_le_card U he.strict.le).trans hsize)
    have step : Metered t f W _ _ _ := Abelian.stage S t hk f (A.lifts S) next scale h hm A ha
    apply Metered.mono step
    · have := B.rank_mono U he.strict
      omega
    rw [hw]
    simpa only [Nat.add_mul, Nat.one_mul] using
      Nat.mul_le_mul_right a (factor_price (B.two_le_width U he.strict))
  | @join B V U low high il ih =>
    have hv : Group.IsSolvable V.group :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective high.strict.le)
    have hw := V.two_le_width U high.strict
    have highCost : Metered t f W _ _ _ := ih hu next hsize h ha
    have lowCost : Metered t f W _ _ _ := il hv _ ((Subgroup.card_le_of_le high.strict.le).trans hsize) highCost
      (Nat.mul_pos (Nat.pow_pos (show 0 < V.width U by omega)) ha)
    have hl := B.rank_mono V low.strict
    have ht := V.rank_mono U high.strict
    apply Metered.mono lowCost
    · omega
    rw [← mul_assoc, ← mul_pow, B.width_mul V U low.strict.le high.strict.le]

theorem lower_within (hN : t.measure R ≤ W) (hop : t.measure R ^ r.operation ≤ W)
    (hsize : Nat.card U.group ≤ t.measure R ^ 4) (hb : x.b ≤ t.measure R)
    (h : Metered t f W 0 1 next)
    (ρ : RightAction H (Fin n)) (hρ : B.group.comap D.project ≤ ρ.toPerm.ker)
    (z : Cells H n) (hpos : 1 ≤ n) (hn : n ≤ t.measure R ^ 4) (hz : SmallCells s z) :
    Query.Within (fun q => q.val.measure R) f (lower D S t hk T hu next ρ hρ z)
      ⟨W ^ 61, W ^ 61, W ^ 13⟩ := by
  have scale : Label.Scale R r t W := ⟨hN, hop⟩
  have he := lower_metered D S t hk T hu next f scale hsize h le_rfl ρ hρ z hpos hn hz
  have hd : U.rank - B.rank + 1 ≤ W ^ 3 :=
    Size.add scale.two (((Nat.sub_le _ _).trans U.rank_bound).trans
      (Nat.pow_le_pow_left (hb.trans hN) 2)) (Nat.one_le_pow _ _ scale.one)
  have hc := Nat.pow_le_pow_left (Abelian.rows scale ((B.width_le_card U T.strict.le).trans hsize)) 4
  rw [← pow_mul] at hc
  have hv : charge W n (0 + (U.rank - B.rank)) (B.width U ^ 4 * 1) ≤ W ^ 61 := by
    rw [Nat.zero_add, Nat.mul_one]
    exact Size.mul (Abelian.square scale hn) (Size.mul (Size.mul hd hc) (le_refl (W ^ 34)))
  exact Charges.raise he hv hv le_rfl

end GI.Vector.Homogeneous.Terminal.Row
