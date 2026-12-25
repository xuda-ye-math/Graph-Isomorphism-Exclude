module

public import Isomorphism.First.Enumeration.Mixed.Evaluation.Counters

@[expose] public section

/-!
# Running the mixed evaluator with a weighted guide
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer GI.Primitive
open GI.Position.Batches.Mixed.Vector.Enumeration


open GI.RAM.ShortRead

namespace Admissible

variable {x : Cell} {s : Scales} (h : Admissible x s)

abbrev inner :=
  letI := x.widened.pointType
  GI.Position.Batches.Mixed.Vector.Enumeration.enumerate (p := x.p) x.node s
    x.widened.anchor_injective x.positive h.degree rfl h.count h.depth h.gamma x.job.B.e

end Admissible

namespace EnumerationPrices

variable {α : Type} {Γ : Context α} {x : α → Cell} {s : α → Scales}
    (p : EnumerationPrices Γ x s) (h : Feed Γ x) (r : Roster Γ x)
include p h r

theorem visible : Prime.Visible Γ (fun i => (p.valid i).job) := by
  let y := fun i => (p.valid i).job
  have g := h.generators
  have gen : Mail.Generators Γ y :=
    ⟨g.prime,g.n,g.m,g.source,g.target,g.coeffAt,g.actions⟩
  have w := Mail.packet_of_generators (x := y) gen
    ⟨r.positions,r.positions.add r.points,p.masks r,(p.counters r).parameter,
      r.actual,fun i => (p.valid i).good⟩
    ⟨r.positions,r.points,⟨_,p.masks r,fun _ => le_rfl⟩,r.anchors⟩
    r.ambient ⟨r.flags.flags,r.flags.rows⟩
  exact Mail.visible (x := y) w (fun i => (x i).ordered)
    (fun i => (p.valid i).good) (p.counters r) (fun i => (x i).genuine)

theorem answer :
    Word Γ (fun i => Pullback.reply (x i).act (p.valid i).inner.answer) :=
  Cut.answer (x := fun i => (p.valid i).job) (p.visible h r) (p.counters r)
    (fun i => (x i).faithful) (fun i => (x i).genuine)

end EnumerationPrices
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM
