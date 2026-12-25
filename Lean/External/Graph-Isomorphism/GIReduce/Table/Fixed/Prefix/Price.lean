module

public import GIReduce.Table.Fixed.Prefix.Run

@[expose] public section

/-!
# Cost below a small solvable normal subgroup

Along the refined interval every chief step is abelian. The product
of its section orders telescopes to the index of the bottom endpoint
in the top endpoint. This one index bounds the total amplification
of the cost of the supplied continuation.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.ChiefStep GI.Tables.Fixed.Cost GI.Tables.PrimitiveCost

variable {G H : Type} [Group G] [Group H] {s d k n i j a b : ℕ}
    {x : ImageTask d k} {R : Numbered d s G} {r : Rates} {t : Tables.Input G}
    {K : Subgroup H} {f : Replies R r t} {next : Solver R r t K}

theorem Metered.mono (h : Metered t f i a next) (hi : i ≤ j) (hc : a ≤ b) :
    Metered t f j b next := by
  intro n ρ hb z hpos hn hz
  have hu : charge (L R r t) n i a ≤ charge (L R r t) n j b :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ hi) hc))
  exact Charges.raise (h ρ hb z hpos hn hz) hu hu le_rfl

namespace Prefix

variable (D : Projection d s x.b H x.P) (S : Scope R H) (t : Tables.Input G)
    (hd : 1 ≤ d) (M : Merge r d) {B U : Node x}
    (T : Prefix B U) (tail : At D R r t U) (f : Replies R r t)

theorem metered (hm : M.Priced) (hu : Group.IsSolvable U.group)
    (hsize : Nat.card U.group ≤ t.measure R ^ 4)
    (h : Metered t f i a tail) (ha : 1 ≤ a) :
    Metered t f (i + (U.rank - B.rank)) (B.width U ^ 4 * a)
      (T.run D S t hd M tail) := by
  induction T generalizing i a with
  | @one B U he =>
    have hl := B.two_le_width U he.strict
    have hb := (Pull.abelian D.project D.onto).mpr (B.chief_abelian U he hu)
    have hr : Factor.radix (B.group.comap D.project) (U.group.comap D.project) = B.width U := by
      rw [Factor.radix,ite_eq_left hb,Pull.order D.project D.onto,B.width_exact U he.strict.le]
    apply Metered.mono ((D.factor (B.factor U he)).stage_price S t hd M f tail hm h ha
      (fun h => (h hb).elim) (hr.le.trans ((B.width_le_card U he.strict.le).trans hsize)))
    · have := B.rank_mono U he.strict
      omega
    rw [hr]
    simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right a (factor_price hl)
  | @join B V U low high il ih =>
    have hv : Group.IsSolvable V.group :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective high.strict.le)
    have hw := V.two_le_width U high.strict
    have hh : Metered t f _ _ _ := ih tail hu hsize h ha
    have he : Metered t f _ _ _ := il _ hv ((Subgroup.card_le_of_le high.strict.le).trans hsize) hh
      (Nat.mul_pos (Nat.pow_pos (show 0 < V.width U by omega)) ha)
    have hl := B.rank_mono V low.strict
    have ht := V.rank_mono U high.strict
    apply Metered.mono he
    · omega
    rw [← mul_assoc,← mul_pow,B.width_mul V U low.strict.le high.strict.le]

theorem within (hm : M.Priced) (hu : Group.IsSolvable U.group)
    (hsize : Nat.card U.group ≤ t.measure R ^ 4) (hb : x.b ≤ t.measure R)
    (h : Metered t f 0 1 tail)
    (ρ : RightAction H (Fin n)) (hk : B.group.comap D.project ≤ ρ.toPerm.ker)
    (z : Cells H n) (hpos : 1 ≤ n) (hn : n ≤ t.measure R ^ 4) (hz : SmallCells s z) :
    Query.Within (fun q => q.val.measure R) f (T.run D S t hd M tail ρ hk z)
      (bill R r t (L R r t ^ 61)) := by
  have he := T.metered D S t hd M tail f hm hu hsize h le_rfl ρ hk z hpos hn hz
  have h₂ : 2 ≤ L R r t := two R t r 0
  have hd : U.rank - B.rank + 1 ≤ L R r t ^ 3 :=
    Size.add h₂ (((Nat.sub_le _ _).trans U.rank_bound).trans
      (Nat.pow_le_pow_left (hb.trans (packet R t r 0)) 2)) (Nat.one_le_pow _ _ (by omega))
  have hsq : n ^ 2 ≤ L R r t ^ 8 := by
    rw [show 8 = 4 * 2 from rfl, Nat.pow_mul]
    exact Nat.pow_le_pow_left (rows R r t hn) _
  have hc := Nat.pow_le_pow_left (rows R r t ((B.width_le_card U T.strict.le).trans hsize)) 4
  rw [← pow_mul] at hc
  have hv : charge (L R r t) n (0 + (U.rank - B.rank)) (B.width U ^ 4 * 1) ≤
      L R r t ^ 61 := by
    rw [Nat.zero_add,Nat.mul_one]
    exact Size.mul hsq (Size.mul (Size.mul hd hc) (le_refl ((L R r t) ^ 34)))
  exact Charges.raise he hv hv le_rfl

end Prefix
end GI.Tables.Fixed
