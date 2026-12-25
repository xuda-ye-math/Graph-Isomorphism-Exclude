module

public import GIReduce.Table.Fixed.Prepare

@[expose] public section

/-!
# Solving a parent pair at an abelian layer

The continuation is the solver for the strictly shorter upper series.
One call to that solver is made per target label. Its rows carry the
numbered conjugation action. The original alignment is restored before
combining the returned cosets.
-/

namespace GI.Tables.Fixed.OrbitLayer

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    {B U : Subgroup H} [B.Normal] [U.Normal] [DecidablePred (· ∈ B)]
    {ρ : RightAction H (Fin n)} (p : OrbitLayer ρ U) (L : Transversal B U)
    (a : Fin p.count) (c : Cells H n) (u : H)
    (next : Cells H L.reps.length → Cmd R r t (Answer H))

def trial (i : L.Index) : Cmd R r t (Answer H) :=
  let v := target L u i
  (p.prepare S r t hd L a c v).bind fun grid =>
    (next grid).bind fun z => .done (shift v z)

def abelian : Cmd R r t (Answer H) := S.gather (p.trial S r t hd L a c u next)

variable (f : Replies R r t)
    (hb : B ≤ ρ.toPerm.ker) (hc : Compatible ρ (entries c))
    (ih : ∀ grid, Compatible L.action (entries grid) → Valid f (next grid) →
      Exact ((next grid).run f) (Matches L.action (entries grid)))

include hc ih in
theorem trial_exact (i : L.Index) (h : Valid f (p.trial S r t hd L a c u next i)) :
    Exact ((p.trial S r t hd L a c u next i).run f) (p.translated L a (entries c) u i) := by
  let v := target L u i
  rw [trial, valid_bind, valid_done] at h
  have he := p.prepare_exact S r t hd L a c v f h.1
  have hv := ih _ (he.symm ▸ p.branch_compatible L a _ v hc.ternary) h.2
  rw [Exact, he] at hv
  rw [trial, Query.run_bind, Query.run_bind, Query.run, Exact, shift_exact, hv]
  rfl

include hb hc ih in
theorem abelian_exact (h : Valid f (p.abelian S r t hd L a c u next)) :
    Exact ((p.abelian S r t hd L a c u next).run f)
      (p.layer.table (entries c) a (p.action.act a u)) := by
  rw [← p.all_branches L a _ u hb]
  exact S.gather_exact _ f _ (p.branches_closed L a _ u hb hc)
    (p.trial_exact S r t hd L a c u next f hc ih) h

theorem abelian_compact : Compact s ((p.abelian S r t hd L a c u next).run f) :=
  S.gather_compact _ f

def abelianLimits (n m : ℕ) (q : Query.Limits) : Query.Limits :=
  let b := prepareLimits (R := R) r t n m
  ⟨m * (s ^ 2 + 1) * t.measure R ^ r.operation + m * (b.work + q.work),
    m * (b.calls + q.calls), q.bits⟩

theorem abelian_within {q : Query.Limits} (hq : t.measure R ^ 13 ≤ q.bits)
    (hs : SmallCells s c)
    (hi : ∀ grid, SmallCells s grid → Query.Within (fun z => z.val.measure R) f (next grid) q) :
    Query.Within (fun z => z.val.measure R) f (p.abelian S r t hd L a c u next)
      (abelianLimits (R := R) r t n L.reps.length q) := by
  let b := prepareLimits (R := R) r t n L.reps.length
  apply Scope.gather_within (b := ⟨b.work + q.work, b.calls + q.calls, q.bits⟩)
  intro i
  let v := target L u i
  have h := p.prepare_within S r t hd L a c v f hs
  apply Charges.bind (k := fun grid => (next grid).bind fun z => .done (shift v z))
    (Charges.raise h le_rfl le_rfl hq)
  rw [Query.Within, Query.localCost_bind, Query.localCost, Nat.add_zero,
    Query.requests_bind, Query.requests, List.append_nil]
  exact hi _ (p.prepare_compact S r t hd L a c v f)

end GI.Tables.Fixed.OrbitLayer
