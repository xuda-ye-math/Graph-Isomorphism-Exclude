module

public import GITheory.Bound.SingleExponential.Scale
public import Isomorphism.First.Enumeration.Table.Installed
public import Isomorphism.SingleExponential.Tables.Installation

@[expose] public section

/-!
# Ordinary and quotient tables with the short work allowance

For a quotient presentation, the ambient degree is the sum of the
class parameter and the number of points in the supplied packet.
Only the class parameter enters the exponential. Both traversals
compute their request threshold from the same bound on its size.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Quartic.TableRAM.SingleExponential

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables GI.SingleExponential

private theorem allowance (d : ℕ) (hd : 5 ≤ d) :
    GI.Enumeration.requestScale d ≤ GI.SingleExponential.workScale d ^ 64 :=
  request_le_work_pow ((by decide : 2 ≤ 5).trans hd)

private abbrev quotient (x : Lifted.Instance) : Instance where
  d := x.d
  s := x.s
  main := x.main
  hd := x.hd
  G := x.G
  L := x.L
  k := x.d + x.s
  hk := Nat.le_add_right _ _
  R := x.R
  t := x.t
  μ := x.μ
  hg := x.hg
  hv := x.hv
  f := x.f
  script := x.script

theorem lifted : Lifted.ComputesAt GI.SingleExponential.workScale := by
  intro α Γ x degree work input valid ports
  have size := (read (x := fun i => (x i).session) input).1.degree
  have request := GI.RAM.First.Cap.capped (GI.RAM.First.Cap.fixed_power work 64) (GI.RAM.First.Cap.square degree)
  exact computes (fun i => quotient (x i)) degree (degree.add size)
    (request.congr (fun i => min_eq_right (allowance _ (x i).hd))) input valid ports

theorem matching {a : ℕ} (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a) :
    EnumerationComputes (fun d hd => Ordinary.Matching.tables r hd (aut d hd)) GI.SingleExponential.workScale := by
  let M := fun d hd => Fixed.Prefix.service r hd (aut d hd)
  have residual : EnumerationResidualRuns M := Primitive.enumerationResidual (r := r)
    (Primitive.Abelian.enumerationAffine aut) Primitive.Labelled.Interpreter.enumerationDirect aut
  have stage : EnumerationStageRuns M := EnumerationCellRuns.stage (EnumerationResidualRuns.cells residual)
  exact enumerationReductionAt M allowance
    (fun d hd => Fixed.Prefix.service_priced r hd (aut d hd))
    (EnumerationStageRuns.transitive stage
      (fun d hd => Fixed.Prefix.service_correct r hd (aut d hd)))

end GI.Quartic.TableRAM.SingleExponential
