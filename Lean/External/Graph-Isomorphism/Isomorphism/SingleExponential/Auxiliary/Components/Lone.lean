module

public import Isomorphism.SingleExponential.Auxiliary.Components.Frame
public import Isomorphism.SingleExponential.Auxiliary.Components.Return
public import Isomorphism.SingleExponential.Auxiliary.Double.Pending

@[expose] public section

/-!
# A singleton failed orbit

The row stabilizer is the whole current subgroup. Reuse its normal
display and delegate directly at the smaller rectangle dimension.
The answer is needed only as a necessary condition on the parent.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive First.Quartic.Inflation Affine.Mixed GI.Position.BudgetTest
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

structure Lone (w : Site) extends Failed w where
  hs : o.count = 1
  strict : toPart.q.dimension < w.j.dimension

namespace Lone

variable {w : Site} (a : Lone w)

abbrev index : a.o.Index := ⟨0,a.q.nonempty a.o a.hf⟩
abbrev e := a.q.single a.o a.hf a.index a.hs

variable (d : Displayed w.x)

include d in
theorem series : Series a.e.G := by
  let : Finite w.j.charged.G := w.j.charged.D.finite
  change Series w.x.K
  cases d with
  | trivial _ => exact Series.trivial _
  | product _ _ h _ _ _ _ => exact h.series.transport (actionEquiv w.x).symm

abbrev job := a.e.job (a.series d)

theorem goal : (a.job d).charged.T = a.o.joint a.q.x.val a.q.y.val :=
  (a.e.job_solutions _).trans (a.q.single_goal a.o a.hf a.index a.hs)

theorem nonfull : (a.job d).charged.T ≠ Set.univ :=
  fun h => a.hf ((a.goal d).symm.trans h)

theorem keep : w.goal ⊆ (a.job d).charged.T :=
  a.keeps.trans ((a.o.keeps _ _).trans (a.goal d).symm.subset)

theorem smaller : (a.job d).charged.M < w.j.charged.M :=
  Nat.mul_lt_mul_of_pos_left ((a.e.job_dimension _).trans_lt
    ((a.q.single_bound a.o a.hf a.index a.hs).trans_lt a.strict)) (by decide)

abbrev frame := Relay.localFrame w.x (a.job d).charged.T (a.job d).charged.ht
  (a.job d).charged.M (a.job d).charged.hM

abbrev child := entries.ordinary (a.job d) (a.frame d)

def display : entries.normal (a.child d) := Relay.display w.x _ _ _ _ d

theorem inherited : w.x.size.Inherited (a.child d).size :=
  Frame.inherited w.x.K _ _ _ _ w.x le_rfl w.x.localList w.x.local_top

def answer (r : (a.child d).Restriction) : Nonfull w.goal :=
  (Return.result (a.frame d) rfl (a.nonfull d) r).weaken (a.keep d)

def recover (r : (a.child d).Restriction) : w.x.Restriction :=
  returnTo w.x (a.answer d r)

variable {c : ℕ}

def instruction : (entries.ordinary w.j w.x).Instruction entries.normal c :=
  .smaller (a.child d) (a.display d) (a.inherited d) (a.smaller d) (a.recover d)

theorem preserves (f : entries.Steps c) {j : (entries.contract f).Job}
    (hj : j ∈ (entries.contract f).requests (entries.ordinary w.j w.x)
      (a.instruction d)) :
    entries.space (Contract.Job.node (entries.contract f) j).p ≤ w.j.env := by
  obtain rfl := List.mem_singleton.mp hj
  change (a.e.job _).env ≤ w.j.env
  rw [Entry.job_env]
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

end Lone
end GI.RAM.Auxiliary.SingleExponential.Components
