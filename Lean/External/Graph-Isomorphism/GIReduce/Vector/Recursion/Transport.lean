module

public import GIReduce.Vector.Recursion.Dispatch
public import GIReduce.Vector.Recursion.Total

@[expose] public section

/-!
# The weighted mixed transporter and its request bound

The only assumptions beyond the input are the named auxiliary solver
and the restoration operations. Internal intersection uses a direct
algorithm. The two counts are for the executed recursion, including
repeated calls and unsuccessful branches. They are not bit estimates.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

variable (aux : Auxiliary.Solver.{u,w} F)
variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
variable [Finite F] (ops : Operations.{u} P F)

def visits := z.nodes e (fun x => x.resolve aux e ops)
def work := z.requests e (fun x => x.resolve aux e ops) ops

theorem transport (hz : z.N.degree = W.D) :
    let out := (z.solve aux e ops).answer
    answers out = z.N.solutions ∧ Short out ∧
      z.visits aux e ops ≤ 2^(factor*z.scale) ∧
      z.work aux e ops ≤ 2^(totalFactor*z.scale) :=
  ⟨(z.solve aux e ops).sound,(z.solve aux e ops).short,
    z.node_bound e _ hz,z.request_bound e _ ops hz⟩

end State

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

variable (N : Node.{u} G ι P F t) (s : Scales)
    (hd : 5 ≤ s.d) (hg : Gamma s.d N.initialGroup) (hD : N.degree ≤ s.d^10)
    (hp : N.degree ≤ 2^t) (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)
    (aux : Auxiliary.Solver.{u,w} F)
variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
variable [Finite F] (ops : Operations.{u} P F)

def initial :=
  start N s N.localWidths hd (Sizes.of_gamma hg) hD hp ht ht' (N.localWidths_valid ht)

def omegaWeight := omegaSum (N.width N.localWidths)

include hd hg hD hp ht ht' in
theorem weighted_transport :
    let z := initial N s hd hg hD hp ht ht'
    let out := (z.solve aux e ops).answer
    answers out = mixedSet (N.D.action.comap N.η) N.C N.x N.y ∧ Short out ∧
      z.visits aux e ops ≤ 2^(State.factor*(omegaWeight N+s.d)) ∧
      z.work aux e ops ≤ 2^(State.totalFactor*(omegaWeight N+s.d)) :=
  (initial N s hd hg hD hp ht ht').transport aux e ops rfl

end GI.Position.Batches.Mixed.Vector
