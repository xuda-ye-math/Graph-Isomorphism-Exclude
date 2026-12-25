module

public import GIReduce.Table.Label.ShortPrice
public import GIReduce.Table.Label.LocalPrice

@[expose] public section

/-!
# Cost of a cluster table

Long clusters use the smaller of the stabilizer image and the power
set of the points, after computing the image order by sifting.
Each cluster pair uses the same scale regardless of which local
alternative applies.
-/

namespace GI.Tables.Label.Point

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d W : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} (S : Scope R H)
    {M K : Subgroup H} (p : Point M K) (c : Cells H p.size) (a b : Fin p.clusters)
    (u : H) (h : Scale R r t W) (hp : p.BoundedBy d W)

include h hp

theorem scan_bound (hl : Nat.card (p.children a).action.toPerm.range ≤ W) :
    p.scanUnits S a * t.measure R ^ r.operation ≤ W ^ 18 := by
  have hg := (Scope.stabilizer S.base p.outer a).length.trans h.sq
  have ho := (Image.order_exact _ _ (p.base S a).generated).le.trans hl
  have hw := PrimitiveCost.reserve h.two ho (Size.up h.two hg (by decide : 2 ≤ 3))
  have ha := Size.mul (Size.one hp.clusters) (Size.mul (Size.one h.two) (S.length.trans h.sq))
  have hb := Size.mul (Size.plus h.two (Size.one hp.size) (Size.one h.one)) h.gens
  exact Size.mul (Size.plus h.two (Size.plus h.two ha hb) hw) (Size.one h.operation)

variable (hd : 1 ≤ d) (f : Replies R r t) (hc : SmallCells s c)

include hc

theorem list_within (hl : Nat.card (p.children a).action.toPerm.range ≤ W) :
    Query.Within (fun q => q.val.measure R) f (S.listed r t hd p.layer a c u (p.lifts S a))
      ⟨W ^ 21, W ^ 3, W ^ 13⟩ := by
  have hv := Size.one ((p.lifts_count S a).le.trans hl)
  have ha := Size.add h.two (Size.one hp.size) (Size.one h.two)
  have hf := Size.one h.operation
  have he := Size.mul (Size.mul hv h.gens) hf
  have hi := Size.plus h.two (Size.mul (Size.mul ha h.gens) hf)
    (Size.mul ha (h.fee 15))
  apply Charges.raise (S.listed_within r t hd p.layer a c u _ f hc)
  · exact Size.plus h.two he (Size.mul hv hi)
  · exact Size.mul hv (Size.add h.two (Size.one hp.size) (Size.one h.one))
  · exact Nat.pow_le_pow_left h.packet _

theorem local_within :
    Query.Within (fun q => q.val.measure R) f (p.localMatch S r t hd c a u)
      ⟨W ^ 29, W ^ 3, W ^ 26⟩ := by
  unfold localMatch
  split
  · apply Charges.raise (p.short_within S c a u _ h hp f hc) le_rfl _ le_rfl
    exact Nat.one_le_pow _ _ h.one
  · rename_i hs
    have hl := hp.localOrder a (Nat.lt_of_not_ge hs)
    rw [p.order_exact S a]
    split
    · rename_i he
      rw [min_eq_left he] at hl
      have hw := Size.plus h.two (p.scan_bound S a h hp hl) (le_refl (W ^ 21))
      apply Charges.raise _ (Size.up h.two hw (by decide : 22 ≤ 29)) le_rfl
        (Nat.pow_le_pow_right h.one (by decide : 13 ≤ 26))
      exact Charges.charge _ (p.list_within S c a u h hp hd f hc hl)
    · rename_i he
      rw [min_eq_right (le_of_not_ge he)] at hl
      exact Charges.raise ((p.aligned c a u).subsets_bound S h hp.clusters
        ((p.layer.count_le a).trans hp.size) hl hd f hc)
        (Nat.pow_le_pow_right h.one (by decide)) le_rfl (Nat.pow_le_pow_right h.one (by decide))

theorem pair_within :
    Query.Within (fun q => q.val.measure R) f (p.pair S r t hd c a b)
      ⟨W ^ 30, W ^ 3, W ^ 26⟩ := by
  have ha := Size.mul (Size.add h.two (Size.one hp.clusters) (Size.one h.one)) h.raw
  have hb := Nat.pow_le_pow_left (Size.add h.two (Size.one hp.size) (Size.one h.one)) 3
  rw [← Nat.pow_mul] at hb
  have he := Size.plus h.two ha (Size.mul hb h.gens)
  have hw := Size.plus h.two (Size.mul he (Size.one h.operation)) (le_refl (W ^ 29))
  apply Charges.raise _ hw le_rfl le_rfl
  apply Charges.charge
  split
  · exact Charges.done _
  · exact p.local_within S c a _ h hp hd f hc

theorem cluster_within :
    Query.Within (fun q => q.val.measure R) f (p.clusterTable S r t hd c)
      ⟨W ^ 32, W ^ 5, W ^ 26⟩ := by
  have he := Nat.pow_le_pow_left hp.clusters 2
  apply Charges.raise (matrix_within _ _ (fun a b => p.pair_within S c a b h hp hd f hc))
  · exact Size.mul he le_rfl
  · exact Size.mul he le_rfl
  · exact le_rfl

end GI.Tables.Label.Point
