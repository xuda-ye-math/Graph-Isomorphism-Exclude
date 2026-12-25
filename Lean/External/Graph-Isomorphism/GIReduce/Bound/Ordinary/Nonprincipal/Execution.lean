module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Nonprincipal.Script

@[expose] public section

/-!
# Substituting handlers into the actual nonprincipal payload

A stage handler has an ordinary allowance and an equation allowance.
The actual schedule has at most one of each. The output compression
is applied before casting to the auxiliary address.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary
open GI.Abelian.Preliminary GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k e : ℕ} {j u : Internal d} {hd : 5 ≤ d} {p : Monomial}
    {R : Ordinary.Frame j} {F : Ordinary.Frame u}

namespace Payload

open GI.FiniteAlgebra.Transport

variable (y : Payload R p e hd k)

universe m i

variable {c : Rules} {B : GI.Tasks.Branch.{m,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request c => z.val.Reply) x}
    {work calls : ℕ}

abbrev Handlers (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    (work calls : ℕ) :=
  GI.Abelian.Preliminary.Controller go y.script y.stageGood (GI.CFSG.Scale.ledger * y.price) y.price work calls

def execute (t : y.Handlers go work calls)
    (hk : (B.label x).kind = .preliminary) (hm : B.mass x = y.price)
    (e : y.Reply = B.Reply x) (sound : ∀ u, y.Good u → B.Good x (cast e u)) :
    GI.Tasks.Branch.Action go (0 + 3*work) (3*calls) := by
  refine t.action hk ?_ ?_ (fun u => cast e (y.finish u)) (fun f => (y.schedule f).1)
    (fun f => (y.schedule f).2.le) (fun f h => sound _ (y.correct f h))
  · rw [hm,Nat.cast_mul]
  rw [hm]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)

end Payload
end GI.Faithful.Ordinary.OrbitSolver
