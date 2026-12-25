module

public import GIReduce.Vector.Execution.Cost
public import GIReduce.Auxiliary.Scan

@[expose] public section

/-!
# A direct implementation and its explicit auxiliary test bound

This specialization uses the complete small-group scan on every span
request and an orbit search on every solvable linear request. It
illustrates the separation of the recursion count from the costs of
those two algorithms. No bound on the orbit search is assumed here.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.FiniteAlgebra GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

def tests : z.Detailed → ℕ
  | ⟨⟨.inl ⟨i,j,.inl g⟩,_⟩,_⟩ =>
    let := z.N.A.ambientEq
    (z.auxInput i j g).listing.length
  | _ => 0

theorem tests_le (q : z.Detailed) :
    z.tests q ≤ 2^((24*letterFactor)*(W.s.d*W.s.r)) := by
  rcases q with ⟨⟨⟨i,j,g|q|q|q⟩|q,h⟩,a⟩
  · let := z.N.A.ambientEq
    let p := z.auxInput i j g
    exact p.listing_length.trans (p.count_le.trans (letter_scan _ (z.letters i)))
  all_goals exact Nat.zero_le _

variable [Finite F] (ops : Operations.{u} P F)

def scanTests := z.charge e (Auxiliary.scanSolver e) ops (fun x => x.tests)

theorem scanTests_le (hz : z.N.degree = W.D) :
    z.scanTests e ops ≤ 2^(totalFactor*z.scale+(24*letterFactor)*(W.s.d*W.s.r)) := by
  rw [pow_add]
  exact z.charge_le e (Auxiliary.scanSolver e) ops (fun x => x.tests) (fun x => x.tests_le) hz

def direct := z.execute e (Auxiliary.scanSolver e) (Operations.mathematical P F)

theorem direct_correct : answers (z.direct e).answer = z.N.solutions ∧
    Short (z.direct e).answer := ⟨(z.direct e).sound,(z.direct e).short⟩

end State

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
  (N : Node.{u} G ι P F t) (s : Scales)
  (hd : 5 ≤ s.d) (hg : Gamma s.d N.initialGroup) (hD : N.degree ≤ s.d^10)
  (hp : N.degree ≤ 2^t) (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

include hd hg hD hp ht ht' in
theorem direct_transport :
    let z := initial N s hd hg hD hp ht ht'
    let out := (z.direct e).answer
    answers out = mixedSet (N.D.action.comap N.η) N.C N.x N.y ∧ Short out ∧
      z.executedRequests e (Auxiliary.scanSolver e) (Operations.mathematical P F) ≤
        2^(State.totalFactor*(omegaWeight N+s.d)) ∧
      z.scanTests e (Operations.mathematical P F) ≤
        2^(State.totalFactor*(omegaWeight N+s.d)+(24*letterFactor)*(s.d*s.r)) := by
  intro z out
  have h := z.direct_correct e
  exact ⟨h.1,h.2,(z.execute_bound e (Auxiliary.scanSolver e)
    (Operations.mathematical P F) rfl).2.2.2,
    z.scanTests_le e (Operations.mathematical P F) rfl⟩

end GI.Position.Batches.Mixed.Vector
