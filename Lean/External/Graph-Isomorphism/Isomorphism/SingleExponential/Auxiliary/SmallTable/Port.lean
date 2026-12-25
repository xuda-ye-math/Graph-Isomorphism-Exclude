module

public import GIMachine.Auxiliary.SingleExponential.SmallTable.Problem
public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Equality
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Plain

@[expose] public section

/-!
# Local execution of all table intersections

Every active request has one block over the original group. Padding
with an empty auxiliary base gives the same two input words. Each
answer is computed locally and contributes an empty external script.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Tables
open GI.Tables.SingleExponential

open GI.Quartic.TableRAM GI.Quartic.TableRAM.Primitive
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.RAM.ShortRead
open GI.Tables.Fixed GI.Tables.Label

namespace Problem

variable (q : Problem)

def session : Session where
  d := q.s
  s := q.s
  G := q.G
  R := q.number
  t := q.t
  r := Plan.rates
  f := Plan.replies q.number q.t
  script _ := []

def single (w : q.session.Request) := w.val.problem.q = 1

abbrev program (hs : 1 ≤ q.s) : q.session.Plan := Plan.command q.number q.t hs

theorem live (hs : 1 ≤ q.s) (w : q.session.Request)
    (hw : q.session.used (q.program hs) w) : q.single w :=
  (Plan.ordinary q.number q.t hs (Plan.replies q.number q.t) w hw).1

end Problem

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {q : α → Problem} (h : Visible Γ q)

include h

theorem plain :
    SessionPort.Plain Γ (fun i => (q i).session) (fun i => (q i).single) := by
  refine ⟨h.degree,fun i w _ => Letters.good (q i).number w.val,?_⟩
  intro β Δ e inc w live hq hl hr
  let R := fun i => (q (e i)).number
  let W := fun i => (w i).overBase
  let P := fun i => (W i).problem.group (addAuxiliary (R i) (W i).extra)
  have h₁ (i : β) : (w i).q = 1 := live i
  have hs := h.degree.weaken inc
  have hn := hq.add (hq.mul hs)
  have hb : Num Δ (fun i => 2 ^ ((w i).q + (w i).q * (q (e i)).s)) :=
    ((Num.const Δ 2).mul (h.budget.weaken inc)).congr fun i => by
      rw [h₁,one_mul,pow_add,pow_one]
  apply Plays.done
  exact Equality.meet_word P hn hb (fun i => (W i).problem.left)
    (fun i => (W i).problem.right)
    (hl.congr fun i => (padded (R i) (w i).left).symm)
    (hr.congr fun i => (padded (R i) (w i).right).symm)

theorem port (hs : ∀ i, 1 ≤ (q i).s) :
    SessionPort.Plain Γ (fun i => (q i).session)
      (fun i => (q i).session.used ((q i).program (hs i))) :=
  h.plain.restrict _ (fun i => (q i).live (hs i))

end Visible

end GI.RAM.Auxiliary.SingleExponential.SmallTable
