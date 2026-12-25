module

public import Isomorphism.First.Quartic.First.Short
public import Isomorphism.First.Quartic.Projection.Service

@[expose] public section

/-!
# The whole-frame source plan

Push the change of request labels through the adaptive dialogue. Each
original short request now has a single resolver. Its charge covers the
request size as well as the projection cost, including a rejected test.
-/

namespace GI.Quartic.Large.Whole

open GI.Faithful.Ordinary (Rules whole whole_exact)

section

variable {Q R S α β : Type} {r : R → Type} {s : S → Type}

private theorem relabel_bind (ρ : R → S) (q : Query (fun z => s (ρ z)) α)
    (k : α → Query (fun z => s (ρ z)) β) :
    Query.reindex (Reply := s) ρ (q.bind k) =
      (Query.reindex ρ q).bind (fun a => Query.reindex ρ (k a)) := by
  unfold Query.reindex
  induction q <;> simp_all [Query.bind,Query.substitute,Query.request]

private theorem reassign (σ : Q → R) {J : Type} (ρ : J → S)
    (sub : ∀ i : R, Query (fun z => s (ρ z)) (r i))
    (q : Query (fun z => r (σ z)) α) :
    Query.reindex (Reply := s) ρ ((Query.reindex σ q).substitute sub) =
      q.substitute (fun z => Query.reindex ρ (sub (σ z))) := by
  induction q with
  | done => rfl
  | charge _ _ ih => exact congrArg (Query.charge _) ih
  | ask z k ih =>
    change Query.reindex ρ ((sub (σ z)).bind fun a =>
      (Query.reindex σ (k a)).substitute sub) = _
    rw [relabel_bind,Query.substitute]
    exact congrArg (Query.bind _) (funext ih)

end

variable {p : Faithful.Parameters} {d : ℕ} (hd : 5 ≤ d)
    (S : Faithful.Projection d p.index) (x : Faithful.Input d) (j : First p x)

def dispatch (r : Request p j.val) :
    Query (fun y : Proposal p x => y.val.Reply) r.val.Reply :=
  Query.reindex (relabel hd x j) (resolve hd S j.val r)

variable (r : Request p j.val) (g : Replies p x)

theorem dispatch_good (hS : S.Correct) (hg : ∀ y : Proposal p x, y.val.Good (g y)) :
    r.val.Good ((dispatch hd S x j r).run g) := by
  rw [dispatch,Query.reindex_run]
  exact resolve_correct hd S j.val r _ hS (fun _ _ => hg _)

theorem dispatch_fee :
    let a := S.solve (localSize j.val r) r.val.topQuestion (projection_allowed j.val r)
    a.2 + r.val.measure ≤ (dispatch hd S x j r).localCost g := by
  intro a
  rw [dispatch,Query.reindex_cost]
  change a.2 + r.val.measure ≤ a.2 + r.val.fee p.mapPower a.1 + _
  have h₀ : 0 < r.val.measure := (by decide : 0 < 16).trans_le r.val.min_measure
  have h₁ : r.val.measure ≤ r.val.units a.1 := by
    cases a.1 <;> simp only [Faithful.Short.units] <;> omega
  apply le_trans _ (Nat.le_add_right _ _)
  exact Nat.add_le_add_left (h₁.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos h₀))) _

variable {c : Rules} (A : Solvers c) (e : ℕ) (layers : Bound.Monomial) (P : Projections c)
    (i : First (Exact.parameters c e layers) x)

def request (z : (whole i.val).Request c) :
    Query (fun y : Proposal (Exact.parameters c e layers) x => y.val.Reply) z.val.Reply :=
  dispatch hd (P d hd) x i (Exact.asSecond hd e layers i.val z)

theorem normal :
    secondPlan A e layers P d hd x i =
      ((A d hd).expand i.val (whole i.val) (whole_exact i.val)).substitute
        (request hd x e layers P i) := by
  simp only [secondPlan,Passes.second,exactServices,Services.passes,Exact.services,
    Exact.wholeTop,TrivialTop.reduction]
  unfold request dispatch
  have h := reassign (Q := (whole i.val).Request c)
    (J := Quartic.Second (Exact.parameters c e layers) i.val) (α := i.val.Reply)
    (r := fun t : Request (Exact.parameters c e layers) i.val => t.val.Reply)
    (s := fun y : Proposal (Exact.parameters c e layers) x => y.val.Reply)
    (Exact.asSecond hd e layers i.val) (relabel hd x i) (resolve hd (P d hd) i.val)
    ((A d hd).expand i.val (whole i.val) (whole_exact i.val))
  exact h

end GI.Quartic.Large.Whole
