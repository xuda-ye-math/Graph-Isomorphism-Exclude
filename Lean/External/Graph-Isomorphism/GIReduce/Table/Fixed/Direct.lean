module

public import GIReduce.Table.Fixed.First

@[expose] public section

/-!
# Direct solution when the minimal normal subgroup is nonabelian

The parent matrix has only one position. Invoke the nonabelian operation
at that position, with identity alignment, and restore the ambient block
transporter. The multiplicity estimate is proved for this case. No
upper-series construction or abelian mass bound is used.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.ChiefStep GI.Bound

variable {H G : Type} [Group H] [Group G] {s d k : ℕ}

def Scope.self (R : Numbered d s H) : Scope R H where
  embed := MonoidHom.id _
  back := id
  inverse _ := rfl
  gens := R.gens
  generated := R.generated

abbrev First.decideAbelian {x : ImageTask d k} (F : First x) : Decidable (IsMulCommutative F.U) :=
  let S := Scope.self x.base
  decidable_of_iff (F.factor.test S = true) ((F.factor.test_iff S).trans F.abelian)

namespace Direct

variable {R : Numbered d s G} {t : Tables.Input G} {r : Rates}
    (M : Merge r d) (x : Residual R t k) (F : First (task x).image)
    (h : ¬ IsMulCommutative F.U)

def origin : Fin (((task x).first F).orbits x.action).count :=
  ⟨0, OrbitLayer.count_pos _ (x.p.positive x.a)⟩

def one : Cmd R r t (Answer x.acting) :=
  M.call x.scope t ((task x).first F) (mt ((task x).first_abelian F).mp h)
    x.action (task x).low_eq.le (origin x F) 1 x.restricted

def solve : One.Dialogue r R t :=
  (one M x F h).bind fun z => .done (x.restore (shrink x.scope.base z))

variable (f : Replies R r t)

theorem exact_one (hm : M.Correct) (hc : Compatible x.source (entries x.c))
    (hv : Valid f (one M x F h)) :
    Exact ((one M x F h).run f) (Matches x.action (entries x.restricted)) := by
  have he := hm x.scope t ((task x).first F) (mt ((task x).first_abelian F).mp h)
    x.action (task x).low_eq.le (origin x F) 1 x.restricted f (x.compatible hc) hv
  exact Eq.trans he (OrbitLayer.complete (((task x).first F).orbits x.action)
    ((task x).first_transitive F) _ _ _)

theorem solve_correct (hm : M.Correct) (hc : Compatible x.source (entries x.c))
    (hv : Valid f (solve M x F h)) :
    Exact ((solve M x F h).run f) x.solutions ∧ Compact s ((solve M x F h).run f) := by
  rw [solve, valid_done] at hv
  rw [solve, Query.run_bind, Query.run]
  refine ⟨x.restore_exact hc ?_, x.restore_small (shrink_compact _ _)⟩
  rw [Exact, shrink_exact]
  exact exact_one M x F h f hm hc hv

theorem solve_within (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (solve M x F h)
      (r.limits (Scales.mk d) (t.measure R)) := by
  rw [solve, Query.Within, Query.localCost_bind, Query.localCost, Nat.add_zero,
    Query.requests_bind, Query.requests, List.append_nil]
  exact hm x.scope t ((task x).first F) (mt ((task x).first_abelian F).mp h)
    x.action (task x).low_eq.le (origin x F) 1 x.restricted f
    ((task x).rows.trans (Nat.le_self_pow (by decide) _))
    ((task x).first_short F h) (x.restricted_small hc)

end Direct

end GI.Tables.Fixed
