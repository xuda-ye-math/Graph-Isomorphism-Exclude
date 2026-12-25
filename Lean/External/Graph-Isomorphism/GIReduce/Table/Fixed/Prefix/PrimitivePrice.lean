module

public import GIReduce.Table.Fixed.Prefix.Primitive

@[expose] public section

/-!
# Complete price of the radical primitive solver

The preliminary group computations, the lifts, the prefix traversal
and the direct branch all use the same three bounds as the general
fixed-series solver after the one enlargement by N^14.
-/

namespace GI.Tables.Fixed.Prefix

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {s d k a : ℕ}
    (R : Numbered d s G) (t : Tables.Input G) (r : Rates) (a : ℕ)

theorem local_le : r.localPrice.work.eval (Scales.mk d).P (t.measure R) ≤ limit R t r a := by
  have hn := le_trans (by decide : 2 ≤ 16) (t.min_measure R)
  have h := Monomial.plus_eval r.localPrice.work (fee r a) (Scales.mk d).P_pos hn
  exact ((Nat.le_add_right _ _).trans h).trans ((PrimitiveCost.work R t (rates r a) 0).trans
    (Power.small R (rates r a) t 13))

namespace Factory

variable {R t r a} (I : Factory d k a) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut d a)
    (M : Merge r d) (x : Residual R t k) (f : Replies R (resultRates r a) t)

theorem affine_within (F : First (task x).image) (h : IsMulCommutative F.U)
    (hp : I.Priced r) (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (I.affine hd aut M x F h)
      ⟨limit R t r a ^ 14 + limit R t r a ^ 62,limit R t r a ^ 61,limit R t r a ^ 13⟩ := by
  let P := I.build (task x).image F h
  have he := solve_price hd aut M x P f F h hm hc
  have hl := Power.small R (rates r a) t 13
  have hfee := (PrimitiveCost.bound R t (rates r a) 0 12).trans (Nat.pow_le_pow_left hl 13)
  have hbuild := Size.one ((hp.build _ F h).trans (local_le R t r a))
  have hu := Size.plus (Power.two R (rates r a) t 13) hbuild hfee
  rw [affine,Query.Within,Query.localCost,Query.requests,Query.localCost_bind,
    Query.localCost,Nat.add_zero,Query.requests_bind,Query.requests,List.append_nil]
  exact ⟨Nat.add_le_add hu he.1,he.2⟩

theorem select_within (F : First (task x).image)
    (hp : I.Priced r) (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (I.select hd aut M x F)
      ⟨limit R t r a ^ 14 + limit R t r a ^ 62,limit R t r a ^ 61,limit R t r a ^ 13⟩ := by
  unfold select
  split
  · exact I.affine_within hd aut M x f F _ hp hm hc
  · rename_i h
    have he := Direct.solve_within (M.widen (fee r a)) x F h
      (Power.induced R (rates r a) t 13 (Power.here R t 13) f) (M.priced_widen _ hm) hc
    have hu := Power.resize_within R (rates r a) t 13 (Power.here R t 13) _ f (fun _ => le_rfl) he
    have hl := Power.small R (rates r a) t 13
    exact Charges.raise hu
      (((PrimitiveCost.work R t (rates r a) 0).trans hl).trans
        ((Nat.le_self_pow (by decide : 14 ≠ 0) _).trans (Nat.le_add_right _ _)))
      (((PrimitiveCost.calls R t (rates r a) 0).trans hl).trans (Nat.le_self_pow (by decide) _))
      (((PrimitiveCost.bits R t (rates r a) 0).trans hl).trans (Nat.le_self_pow (by decide) _))

theorem expand_within (hp : I.Priced r) (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (I.expand hd aut M x)
      ⟨limit R t r a ^ 63,limit R t r a ^ 61,limit R t r a ^ 13⟩ := by
  have h₂ := Power.two R (rates r a) t 13
  have hl := Power.small R (rates r a) t 13
  have hfee := Size.mul ((Socle.setup_bound x).trans
    (Nat.pow_le_pow_left ((PrimitiveCost.packet R t (rates r a) 0).trans hl) 12))
    (Size.one ((PrimitiveCost.op R t (rates r a) 0).trans hl))
  have hbuild := Size.one ((hp.first (task x).image).trans (local_le R t r a))
  have hu := Size.plus h₂ hbuild hfee
  have he := I.select_within hd aut M x f (I.first.choose (task x).image).1 hp hm hc
  apply Charges.raise (Charges.charge _ he) _ le_rfl le_rfl
  rw [← Nat.add_assoc]
  exact Size.add h₂ (Size.up h₂ (Size.plus h₂ hu le_rfl) (by decide : 15 ≤ 62)) le_rfl

theorem primitive_priced (hp : I.Priced r) (hm : M.Priced) :
    (I.primitive hd aut M).Priced := by
  intro G _ s R t x f hc
  have h := I.expand_within hd aut M x f hp hm hc
  simp only [resultRates,Power.rates,Rates.limits,PrimitiveCost.power_eval]
  exact h

end Factory
end GI.Tables.Fixed.Prefix
