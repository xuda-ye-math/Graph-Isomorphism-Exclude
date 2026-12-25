module

public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Request
public import GIMachine.First.Quartic.Projection.Inflation.Listed.Model
public import GIReduce.Bound.Quartic.Inflation.Transport.Layer

@[expose] public section

/-!
# Exact equality with the marked traversal

Both membership tests decide membership in the same paired subgroup.
This identifies the original compression with the one on the smaller
comparison model, including the exact retained list of generators.
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked.Request

open GI.Faithful GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport Listed.Anchor

variable (x : Request)

abbrev M := model x.t x.B x.U x.hu
abbrev L := leaf x.t x.B x.U x.hu
abbrev checked := x.M.custom x.L x.vertex

theorem trial_eq :
    x.trial =
      ⟨(x.M.shorten x.checked.answer).map
        (GeneratorCoset.project (MarkedGraph.back x.A)), x.checked.visits⟩ := by
  let := x.B.eqKernel x.U x.hu
  let := Fintype.ofList (x.B.listing x.U x.hu).points (x.B.listing x.U x.hu).full
  let := Wide.subgroup_eq (G := x.t.Source × x.t.Source) x.A
  let R := marks x.t x.B x.U x.hu
  have eq := x.M.member_eq (member R) (member_spec R)
  have h := Layer.Marked.run_eq (x.t.quotient x.B) (x.B.passage x.U x.hu)
    x.t.faithful x.t.faithful_injective (x.B.listing x.U x.hu) x.arg x.inside
  refine h.trans ?_
  unfold checked Listed.Model.shorten Listed.Model.custom Listed.Model.call
  rw [eq]
  rfl

theorem visits : x.checked.visits ≤ 2 ^ (6*x.M.q) := by
  let := x.B.eqKernel x.U x.hu
  have hb : x.trial.visits ≤ 2 ^ (6*x.t.q) :=
    Layer.run_visits _ _ x.t.faithful x.t.faithful_injective (x.B.listing x.U x.hu) x.arg x.inside
  rw [trial_eq] at hb
  exact hb

end GI.RAM.QuarticProjection.Inflation.Marked.Request
