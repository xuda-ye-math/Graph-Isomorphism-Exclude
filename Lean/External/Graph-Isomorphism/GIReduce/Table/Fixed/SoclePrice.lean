module

public import GIReduce.Table.Fixed.Socle

@[expose] public section

/-!
# Separate costs for the minimal normal subgroup and the affine branch

All prices refer to the same packet. No bound on higher chief factors
is used in the nonabelian branch. The numerical estimates enter the
affine branch only.
-/

namespace GI.Tables.Fixed.Socle

open GI.Faithful GI.Bound GI.Tables.Fixed.Cost GI.Tables.PrimitiveCost

variable {G : Type} [Group G] {s d k : ℕ}
    {R : Numbered d s G} {t : Tables.Input G} {r : Rates}
    (I : Finder d k) (A : Affine d k) (M : Merge r d) (hd : 1 ≤ d)
    (x : Residual R t k) (f : Replies R r t)

theorem setup_bound : setup x ≤ t.measure R ^ 12 :=
  Size.plus (le_trans (by decide) (t.min_measure R)) (extra_bound x)
    (le_refl (t.measure R ^ 11))

theorem affine_within (F : First (task x).image) (h : IsMulCommutative F.U)
    (hp : A.Priced r) (ha : A.AbelianBound) (hn : A.MultiplicityBound)
    (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (affine A M hd x F h)
      ⟨L R r t ^ 13 + L R r t ^ 61, L R r t ^ 61, L R r t ^ 13⟩ := by
  let y := task x
  let D := A.series y.image F h
  have hcost : (y.restore D).sizes.prod ≤ y.N ^ 4 :=
    le_trans (congrArg List.prod (y.restore_sizes D)).le (ha y.image F h)
  have hnarrow := y.restore_narrow D (hn y.image F h)
  have hr : x.degree ≤ t.measure R ^ 4 := y.rows.trans (Nat.le_self_pow (by decide) _)
  have he := (y.restore D).within x.scope t hd M f hm hnarrow hcost x.action le_rfl
    x.restricted (x.p.positive _) hr (x.restricted_small hc)
  have hfee := Size.mul ((y.lift_bound D).trans (Nat.pow_le_pow_left (packet R t r 0) 11))
    (Size.one (op R t r 0))
  have hbuild := Size.one ((hp y.image F h).trans (work R t r 0))
  have hu := Size.plus (two R t r 0) hbuild hfee
  rw [affine, Query.Within, Query.localCost, Query.requests, Query.localCost_bind,
    Query.localCost, Nat.add_zero, Query.requests_bind, Query.requests, List.append_nil]
  exact ⟨Nat.add_le_add hu he.1, he.2⟩

theorem select_within (F : First (task x).image)
    (hp : A.Priced r) (ha : A.AbelianBound) (hn : A.MultiplicityBound)
    (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (select A M hd x F)
      ⟨L R r t ^ 13 + L R r t ^ 61, L R r t ^ 61, L R r t ^ 13⟩ := by
  unfold select
  split
  · exact affine_within A M hd x f F _ hp ha hn hm hc
  · rename_i h
    have he := Direct.solve_within M x F h f hm hc
    exact Charges.raise he
      ((work R t r 0).trans ((Nat.le_self_pow (by decide : 13 ≠ 0) _).trans (Nat.le_add_right _ _)))
      ((calls R t r 0).trans (Nat.le_self_pow (by decide : 61 ≠ 0) _))
      ((bits R t r 0).trans (Nat.le_self_pow (by decide : 13 ≠ 0) _))

theorem expand_within (hi : I.Priced r)
    (hp : A.Priced r) (ha : A.AbelianBound) (hn : A.MultiplicityBound)
    (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (expand I A M hd x)
      ⟨L R r t ^ 62, L R r t ^ 61, L R r t ^ 13⟩ := by
  have h₂ := two R t r 0
  have hfee := Size.mul ((setup_bound x).trans (Nat.pow_le_pow_left (packet R t r 0) 12))
    (Size.one (op R t r 0))
  have hbuild := Size.one ((hi (task x).image).trans (work R t r 0))
  have hu := Size.plus h₂ hbuild hfee
  have he := select_within A M hd x f (I.choose (task x).image).1 hp ha hn hm hc
  apply Charges.raise (Charges.charge _ he) _ le_rfl le_rfl
  rw [← Nat.add_assoc]
  exact Size.add h₂ (Size.up h₂ (Size.plus h₂ hu le_rfl) (by decide : 15 ≤ 61)) le_rfl

theorem primitive_priced (hi : I.Priced r)
    (hp : A.Priced r) (ha : A.AbelianBound) (hn : A.MultiplicityBound)
    (hm : M.Priced) : (primitive I A M hd).Priced := by
  intro G _ s R t x f hc
  have h := expand_within I A M hd x f hi hp ha hn hm hc
  simp only [Fixed.rates, Rates.limits, power_eval]
  exact h

end GI.Tables.Fixed.Socle
