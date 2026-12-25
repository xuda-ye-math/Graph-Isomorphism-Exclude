module

public import GIReduce.Table.Fixed.Joint.Scale

@[expose] public section

/-!
# Discharging the large merge by group-only label construction

The short-power estimate is required only for the price. Exactness
holds for every builder, including when it cannot construct the labels.
On the priced domain, readiness guarantees that the fallback is never
taken. All work after the label construction is charged internally.
-/

namespace GI.Tables.Fixed.Joint

open GI.Faithful GI.Bound GI.Tables.Label

variable {G H : Type} [Group G] [Group H] {s d k : ℕ}
    {R : Numbered d s G} (S : Scope R H) (t : Tables.Input G) (x : Job s H)
    (D : Builder d k) (r : Rates) (hd : 1 ≤ d) (hw : x.Wide (R := R) t k)
    (f : Replies R r t)

namespace Builder

open GI.Tables.Fixed.Joint.Cost

theorem setup_bound (hn : x.n ≤ t.measure R ^ 4) :
    setup s x.n * t.measure R ^ r.operation ≤ B R t r ^ 20 := by
  have h₂ := two R t r
  have ht := Size.plus h₂ (hn.trans (Nat.pow_le_pow_left (packet R t r) 4))
    (Size.one (show 1 ≤ B R t r by omega))
  have hu := Nat.pow_le_pow_left ht 3
  rw [← Nat.pow_mul] at hu
  exact Size.mul (Size.mul hu (Nat.pow_le_pow_left (degree R t r) 4))
    (Size.one (operation R t r))

theorem select_within (hn : x.n ≤ t.measure R ^ 4) (z : (Section.ofJob S x).Labels)
    (hz : z.n ≤ r.auxiliary.eval (Scales.mk d).P (Nat.clog 2 (t.measure R) + 1))
    (ha : allowance z.m z.width ≤ r.localPrice.work.eval (Scales.mk d).P (t.measure R)) :
    Query.Within (fun q => q.val.measure R) f (select S t x r hd (some z))
      ⟨(W R t r ^ 26) ^ 19,(W R t r ^ 26) ^ 2,(W R t r ^ 26) ^ 13⟩ := by
  have he := z.solve_within ((aligned x).nested S) r t hd hz ((aligned x).restricted S) f
    (basis t r S x z hz hn ha) ((operation R t r).trans (larger R t r))
  rw [select,dite_eq_left hz]
  unfold merge
  rw [Query.Within,Query.localCost_bind,Query.localCost,
    Nat.add_zero,Query.requests_bind,Query.requests,List.append_nil]
  exact he

theorem execute_within (hp : D.Ready r) (hn : x.n ≤ t.measure R ^ 4)
    (hs : Factor.ShortPower x.B x.U (t.measure R)) :
    Query.Within (fun q => q.val.measure R) f (execute S t x D r hd hw)
      ⟨(W R t r ^ 26) ^ 20,(W R t r ^ 26) ^ 2,(W R t r ^ 26) ^ 13⟩ := by
  have ht : s + 1 ≤ t.measure R := by have := t.header R; omega
  obtain ⟨z,he,hz,ha,hc⟩ := hp (Section.ofJob S x) _ (wide S t x hw) (t.min_measure R) ht hn hs
  have h₂ := two R t r
  have hh := Size.plus h₂ (Size.one (hc.trans (work R t r))) (setup_bound t x r hn)
  have hf : _ ≤ W R t r := Size.up h₂ hh (by have := exponent_le r; omega)
  have hu : W R t r ≤ W R t r ^ 26 := Nat.le_self_pow (by decide) _
  have h₁ := (h₂.trans (larger R t r)).trans hu
  have hq := select_within S t x r hd f hn z hz ha
  simp only [execute,he]
  exact Charges.raise (Charges.charge _ hq)
    (Size.plus h₁ (Size.one (hf.trans hu)) le_rfl) le_rfl le_rfl

def prices (r : Rates) : Prices :=
  let w := PrimitiveCost.power (PrimitiveCost.power (scale r) (exponent r + 2)) 26
  ⟨PrimitiveCost.power w 20,PrimitiveCost.power w 2,PrimitiveCost.power w 13⟩

def rates (r : Rates) : Rates := {r with localPrice := prices r}

def raw : Large r d k where
  call S t x hw := execute S t x D r hd hw

theorem raw_correct : (D.raw r hd).Correct :=
  fun S t x hw f hc hv => execute_exact S t x D r hd hw f hc hv

def reprice {r : Rates} (a : Prices) (M : Large r d k) : Large {r with localPrice := a} d k where
  call := @M.call

theorem reprice_correct {r : Rates} (a : Prices) (M : Large r d k)
    (hp : M.Correct) : (reprice a M).Correct := hp

theorem reprice_priced {r : Rates} (a : Prices) (M : Large r d k)
    (hp : ∀ {G H : Type} [Group G] [Group H] {s : ℕ}
      {R : Numbered d s G} (S : Scope R H) (t : Tables.Input G) (x : Job s H)
      (hw : x.Wide (R := R) t k) (f : Replies R r t),
      x.n ≤ t.measure R ^ 4 → Factor.ShortPower x.B x.U (t.measure R) → SmallCells s x.c →
        Query.Within (fun q => q.val.measure R) f (M.call S t x hw)
          ({r with localPrice := a}.limits (Scales.mk d) (t.measure R))) :
    (reprice a M).Priced := hp

def large : Large (rates r) d k := reprice (prices r) (D.raw r hd)

theorem large_correct : (D.large r hd).Correct := reprice_correct _ _ (D.raw_correct r hd)

theorem large_priced (hp : D.Ready r) : (D.large r hd).Priced := by
  apply reprice_priced (prices r) (D.raw r hd)
  intro G H _ _ s R S t x hw f hn hs _
  simp only [prices,Rates.limits,PrimitiveCost.power_eval]
  exact execute_within S t x D r hd hw f hp hn hs

end Builder

end GI.Tables.Fixed.Joint
