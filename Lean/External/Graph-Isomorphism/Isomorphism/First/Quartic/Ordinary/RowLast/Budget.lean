module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowLast.Visit
public import Isomorphism.First.Quartic.Ordinary.RowMeet.Compile

@[expose] public section

/-!
# Charging the final ordinary visit

The short program is executed with the caller's saved root. The local
programs and the exit share one larger allowance. The latter also
covers the lengths of the archived state and of the ordinary answer.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Faithful.Linked
open GI.Quartic.Large.Replay (record)
open RowFocus GI.Tasks

variable {t : Raised.Plan}
open GI.Quartic.Large.Linear.Engine (Traversal)
open GI.RAM.QuarticJoined (Pipeline)

structure Budget where
  k : ℕ
  short : Routine
  pass : Round
  traversal : Traversal
  power : ℕ
  cap : ℕ → ℕ
  poly : Poly cap

namespace Budget

variable (b : Budget)

abbrev prefixRun := ElementaryControl.submitter b.short
abbrev exit := Exit.engine b.traversal b.k b.power
abbrev ordinary := b.exit.routine b.k
abbrev state (N : ℕ) := b.cap N + b.short.fee N
abbrev response (N : ℕ) := (N ^ b.power + 2)^5
def base (N : ℕ) := N + b.state N + b.response N + b.ordinary.fee N
def allowance (N : ℕ) := b.pass.allowance (b.base N)
def after (N : ℕ) := 3 + (64+96*b.allowance N)
def total (N : ℕ) := 1 + b.prefixRun.fee N + b.after N

abbrev body := b.pass.pass.code b.k b.ordinary.code
abbrev tail := Pipeline.whenPresent b.body
abbrev code : Block := .seq b.prefixRun.code b.tail

theorem base_poly : Poly b.base :=
  ((Poly.input.add (b.poly.add (routine_poly b.short))).add
    ((power_poly 5).comp ((power_poly b.power).add (Poly.const 2)))).add (routine_poly b.ordinary)

theorem total_poly : Poly b.total :=
  ((Poly.const 1).add (routine_poly b.prefixRun)).add
    ((Poly.const 3).add ((Poly.const 64).add
      ((Poly.const 96).mul (b.pass.poly.comp b.base_poly))))

theorem room (N : ℕ) :
    N ≤ b.base N ∧ b.state N ≤ b.base N ∧ b.response N ≤ b.base N ∧
      b.ordinary.fee N ≤ b.base N := by
  unfold base
  omega

theorem step (N : ℕ) : b.base N ≤ b.allowance N := b.pass.room _

theorem coverage (N : ℕ) : b.allowance N ≤ b.after N ∧ b.after N ≤ b.total N := by
  unfold total after
  omega

end Budget

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

