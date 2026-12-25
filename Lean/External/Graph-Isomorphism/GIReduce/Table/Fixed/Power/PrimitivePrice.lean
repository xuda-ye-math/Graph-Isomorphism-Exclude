module

public import GIReduce.Table.Fixed.Power.Primitive

@[expose] public section

/-!
# Uniform primitive costs after presentation rescaling

The small presentation suffices for all preliminary operations, and
also for the direct nonabelian merge. Its costs are dominated by the
same monomial that pays for the rescaled affine traversal.
-/

namespace GI.Tables.Fixed.Power

open GI.Faithful GI.Bound GI.Tables.Fixed.Cost

variable {G : Type} [Group G] {s d k : ℕ}
    {R : Numbered d s G} {t : Tables.Input G} {r : Rates}
    (I : Finder d k) (A : Affine d k) (e : ℕ) (M : Merge r d) (hd : 1 ≤ d)
    (x : Residual R t k) (f : Replies R (rates r e) t)

theorem affine_within_at (F : First (task x).image) (h : IsMulCommutative F.U)
    (hp : (A.upper (task x).image F h).2 ≤ r.localPrice.work.eval (Scales.mk d).P (t.measure R))
    (ha : (A.series (task x).image F h).sizes.prod ≤ t.measure R ^ (e + 1))
    (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (affine A e M hd x F h)
      ⟨W R r t e ^ 13 + W R r t e ^ 62,W R r t e ^ 61,W R r t e ^ 13⟩ := by
  let y := task x
  let D := A.series y.image F h
  have hcost : (y.restore D).sizes.prod ≤ y.N ^ (e + 1) :=
    le_trans (congrArg List.prod (y.restore_sizes D)).le ha
  have hn := y.restore_narrow D (A.narrow y.image F h)
  have hr : x.degree ≤ t.measure R ^ (e + 1) :=
    y.rows.trans (Nat.le_self_pow (Nat.succ_ne_zero e) _)
  have he := run_within t e x.scope hd M (y.restore D) x.action le_rfl x.restricted f hm
    hn hcost (x.p.positive _) hr (x.restricted_small hc)
  have hl := small R r t e
  have hfee := Size.mul ((y.lift_bound D).trans
    (Nat.pow_le_pow_left ((PrimitiveCost.packet R t r 0).trans hl) 11))
    (Size.one ((PrimitiveCost.op R t r 0).trans hl))
  have hbuild := Size.one (hp.trans ((PrimitiveCost.work R t r 0).trans hl))
  have hu := Size.plus (two R r t e) hbuild hfee
  rw [affine,Query.Within,Query.localCost,Query.requests,Query.localCost_bind,
    Query.localCost,Nat.add_zero,Query.requests_bind,Query.requests,List.append_nil]
  exact ⟨Nat.add_le_add hu he.1,he.2⟩

theorem affine_within (F : First (task x).image) (h : IsMulCommutative F.U)
    (hp : A.Priced r) (ha : Mass A e) (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (affine A e M hd x F h)
      ⟨W R r t e ^ 13 + W R r t e ^ 62,W R r t e ^ 61,W R r t e ^ 13⟩ :=
  affine_within_at A e M hd x f F h (hp _ _ _) (ha _ _ _) hm hc

theorem select_within (F : First (task x).image)
    (hp : A.Priced r) (ha : Mass A e) (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (select A e M hd x F)
      ⟨W R r t e ^ 13 + W R r t e ^ 62,W R r t e ^ 61,W R r t e ^ 13⟩ := by
  unfold select
  split
  · exact affine_within A e M hd x f F _ hp ha hm hc
  · rename_i h
    have he := Direct.solve_within M x F h (induced R r t e (here R t e) f) hm hc
    have hu := resize_within R r t e (here R t e) _ f (fun _ => le_rfl) he
    have hl := small R r t e
    exact Charges.raise hu
      (((PrimitiveCost.work R t r 0).trans hl).trans
        ((Nat.le_self_pow (by decide : 13 ≠ 0) _).trans (Nat.le_add_right _ _)))
      (((PrimitiveCost.calls R t r 0).trans hl).trans (Nat.le_self_pow (by decide : 61 ≠ 0) _))
      (((PrimitiveCost.bits R t r 0).trans hl).trans (Nat.le_self_pow (by decide : 13 ≠ 0) _))

theorem expand_within (hi : I.Priced r)
    (hp : A.Priced r) (ha : Mass A e) (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (expand I A e M hd x)
      ⟨W R r t e ^ 63,W R r t e ^ 61,W R r t e ^ 13⟩ := by
  have h₂ := two R r t e
  have hl := small R r t e
  have hfee := Size.mul ((Socle.setup_bound x).trans
    (Nat.pow_le_pow_left ((PrimitiveCost.packet R t r 0).trans hl) 12))
    (Size.one ((PrimitiveCost.op R t r 0).trans hl))
  have hbuild := Size.one ((hi (task x).image).trans ((PrimitiveCost.work R t r 0).trans hl))
  have hu := Size.plus h₂ hbuild hfee
  have he := select_within A e M hd x f (I.choose (task x).image).1 hp ha hm hc
  apply Charges.raise (Charges.charge _ he) _ le_rfl le_rfl
  rw [← Nat.add_assoc]
  exact Size.add h₂ (Size.up h₂ (Size.plus h₂ hu le_rfl) (by decide : 15 ≤ 62)) le_rfl

theorem primitive_priced (hi : I.Priced r) (hp : A.Priced r) (ha : Mass A e)
    (hm : M.Priced) : (primitive I A e M hd).Priced := by
  intro G _ s R t x f hc
  have h := expand_within I A e M hd x f hi hp ha hm hc
  simp only [rates,Rates.limits,PrimitiveCost.power_eval]
  exact h

end GI.Tables.Fixed.Power
