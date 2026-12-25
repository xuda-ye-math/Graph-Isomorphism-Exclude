module

public import GIReduce.Table.Fixed.Provider

@[expose] public section

/-!
# Replacing the residual primitive operation

Compute a fixed series once, solve the aligned table in the stabilizer
and restore the ambient answer. The stabilizer is local data throughout.
All short requests are on the original G. Shrink and realignment charges
are separate from the series construction and traversal charges.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.Bound GI.Tables.Fixed.Cost GI.Tables.PrimitiveCost

variable {G : Type} [Group G] {s d k : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G}
    (P : Provider d k) (M : Merge r d) (hd : 1 ≤ d) (x : Residual R t k)

def extraUnits :=
  x.m * (2 * R.gens.length) + (x.degree ^ 2 + 1) * (s ^ 2 + 1)

theorem extra_bound : extraUnits x ≤ t.measure R ^ 7 := by
  have h₂ : 2 ≤ t.measure R := le_trans (by decide) (t.min_measure R)
  have hm : x.m ≤ t.measure R := (x.p.parent_count.trans x.rows).trans (by have := t.header R; omega)
  have hrow : x.degree ≤ t.measure R := (task x).rows
  have hdeg : s ≤ t.measure R := (task x).faithful_size
  have h₁ : 1 ≤ t.measure R ^ 2 := Nat.one_le_pow _ _ (by omega)
  exact Size.plus h₂ (Size.mul (Size.one hm) (Size.mul (Size.one h₂) (Size.one (t.gens_le R))))
    (Size.mul (Size.add h₂ (Nat.pow_le_pow_left hrow 2) h₁)
      (Size.add h₂ (Nat.pow_le_pow_left hdeg 2) h₁))

def expand : One.Dialogue r R t :=
  let (D,cost) := P.build (task x)
  .charge (extraUnits x * t.measure R ^ r.operation + cost)
    ((D.run x.scope t hd M x.action le_rfl x.restricted).bind fun z => .done (x.restore z))

variable (f : Replies R r t)

theorem expand_correct (hm : M.Correct) (hv : x.Valid) (h : Orbit.Valid f (expand P M hd x)) :
    Exact ((expand P M hd x).run f) x.solutions ∧ Compact s ((expand P M hd x).run f) := by
  let D := (P.build (task x)).1
  rw [expand, Query.run, Query.run_bind, Query.run]
  rw [Orbit.Valid, expand, Query.requests, Query.requests_bind, Query.requests, List.append_nil] at h
  exact ⟨x.restore_exact hv.1 (D.sound x.scope t hd M f hm x.action le_rfl x.restricted
      (x.compatible hv.1) h),
    x.restore_small (D.compressed x.scope t hd M f x.action le_rfl x.restricted)⟩

theorem expand_within (hp : P.Priced r) (ha : P.AbelianBound) (hn : P.MultiplicityBound)
    (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (expand P M hd x)
      ⟨L R r t ^ 62, L R r t ^ 61, L R r t ^ 13⟩ := by
  let D := (P.build (task x)).1
  have h₂ := two R t r 0
  have hN := t.min_measure R
  have hr : x.degree ≤ t.measure R ^ 4 := le_trans (task x).rows (Nat.le_self_pow (by decide) _)
  have he := D.within x.scope t hd M f hm (hn (task x)) (ha (task x)) x.action le_rfl
    x.restricted (x.p.positive _) hr (x.restricted_small hc)
  have hu := Size.mul ((extra_bound x).trans (Nat.pow_le_pow_left (packet R t r 0) 7))
    (Size.one (op R t r 0))
  have hv := Size.one ((hp (task x)).trans (work R t r 0))
  have ht := Size.up h₂ (Size.plus h₂ hu hv) (by decide : 9 ≤ 61)
  rw [expand, Query.Within, Query.localCost, Query.requests, Query.localCost_bind,
    Query.localCost, Nat.add_zero, Query.requests_bind, Query.requests, List.append_nil]
  exact ⟨Size.add h₂ ht he.1, he.2⟩

def rates (r : Rates) : Rates :=
  let a := scale r 0
  { r with localPrice := ⟨power a 62, power a 61, power a 13⟩ }

def primitive : PrimitiveService (rates r) d k where
  expand _ _ x := expand (r := r) P M hd x

theorem primitive_correct (hm : M.Correct) : (primitive P M hd).Correct :=
  fun _ _ x f hv h => expand_correct P M hd x f hm hv h

theorem primitive_priced (hp : P.Priced r) (ha : P.AbelianBound) (hn : P.MultiplicityBound)
    (hm : M.Priced) : (primitive P M hd).Priced := by
  intro G _ s R t x f hc
  have h := expand_within P M hd x f hp ha hn hm hc
  simp only [rates, Rates.limits, power_eval]
  exact h

end GI.Tables.Fixed
