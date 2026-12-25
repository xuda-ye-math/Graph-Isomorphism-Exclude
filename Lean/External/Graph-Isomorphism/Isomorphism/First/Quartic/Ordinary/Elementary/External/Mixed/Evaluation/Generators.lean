module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Matrices
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Request

@[expose] public section

/-!
# The complete generator packet on the Hom space
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open Cell ShortRead

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Cell}

namespace Feed

variable (h : Feed Γ x)
include h

theorem dims : Dimensions Γ x := ⟨h.fieldData,h.dimension⟩

set_option maxRecDepth 4000 in
theorem target_word : Word Γ (fun i => (x i).job.row (x i).job.N.y) := by
  apply (h.dims.vector (fun i => (x i).target) h.target).congr
  intro i
  change _ = (x i).word ((x i).vector ((x i).A.ρ.act (1 : (x i).C.labels.stabilizer
    (x i).i)⁻¹ (x i).target))
  rw [inv_one,LinearRight.act_one]

theorem actions : Word (Γ.bindFin fun i => (x i).job.N.R.ambient.length)
    (fun z => Mail.matrix (x z.1).job ((x z.1).job.N.R.ambient.get z.2)) := by
  obtain ⟨T,eq,w⟩ := h.lifts
  let n := fun i => (x i).D.ambient.length
  exact (h.dims.liftFin n).action w
    (fun z => (x z.1).D.ambient.get z.2) (fun z => eq z.1 z.2)

set_option maxRecDepth 4000 in
theorem generators : Mail.Generators Γ (fun i => (x i).job) where
  prime := h.fieldData.prime
  n := h.dims.count
  m := h.dims.width.mul h.dims.width
  source := h.dims.vector (fun i => (x i).source) h.source
  target := h.target_word
  coeffAt e k he r s hr hs := (h.dims.pull e k he).coefficient r s hr hs
  actions := h.actions

theorem answer (r : Roster Γ x) (p : Prices Γ x) :
    Word Γ (fun i => Pullback.reply (x i).act
      ((x i).job.N.localSolve (x i).job.B.e (x i).positive
        (p.good i).1 (p.good i).2).answer) :=
  r.answer p h.generators

end Feed

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

