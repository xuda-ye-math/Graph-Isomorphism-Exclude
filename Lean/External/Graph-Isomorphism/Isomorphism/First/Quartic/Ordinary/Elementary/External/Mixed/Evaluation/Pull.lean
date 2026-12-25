module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Suffix
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Replies
public import GIMachine.Quartic.Affine.Induced.Numbered
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Pull

@[expose] public section

/-!
# Pulling the mixed coset back to the coordinate stabilizer
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open GI.Faithful ShortRead GI.Primitive

namespace Cell

variable (x : Cell) {m : ℕ} (u : x.N.G →* Perm m) (v : Descent.View x.N u)

abbrev H := x.C.labels.stabilizer x.i
abbrev K : Subgroup x.H := x.binding
abbrev restricted := u.comp x.H.subtype
abbrev sourceAct := (x.restricted u).comp x.K.subtype
abbrev coset : GeneratorCoset x.K := ⟨x.D.gens,1⟩

theorem injective (v : Descent.View x.N u) : Function.Injective (x.sourceAct u) :=
  (v.faithful.comp x.H.subtype_injective).comp x.K.subtype_injective

abbrev underlying (h : x.job.a.Good) :=
  x.job.N.localSolve x.job.B.e x.positive h.1 h.2

abbrev restore (h : x.job.a.Good) :=
  (Lifts.compute (x.sourceAct u) x.node.representation (x.injective u v) x.node.faithful
    x.D.φ x.D.gens).pullAnswer 1 (x.underlying h).answer

theorem shift (r : Option (GeneratorCoset x.K)) :
    Pullback.reply (x.sourceAct u) r =
      Solvable.reply (x.restricted u) (Dispatch.Result.shift x.K.subtype 1 r) := by
  cases r with
  | none => rfl
  | some a =>
    simp only [Pullback.reply,Solvable.reply,Dispatch.Result.shift,Option.map_some,
      GeneratorCoset.project,mul_one,List.map_map]
    rfl

abbrev localAnswer (h : x.job.a.Good) :=
  let a := x.N.numbered.toPerm.comp (x.H.subtype.comp x.K.subtype)
  let ha := x.N.numberedDomain.faithful.comp
    (x.H.subtype_injective.comp x.K.subtype_injective)
  Dispatch.Result.shift x.K.subtype 1
    (x.node.pull a ha x.D.φ x.D.gens x.D.generated x.D.onto (x.underlying h)).answer

theorem exact (hd : x.d.factorial ≤ 2 ^ x.ℓ)
    (hg : Gamma x.d (x.Y.outer x.D.map.range.subtype).range) :
    Pullback.reply (x.sourceAct u) (x.restore u v (x.good hg hd)) =
    Solvable.reply (x.restricted u) (x.localAnswer (x.good hg hd)) := by
  have h := v.size
  subst m
  have e := v.numbered_eq
  subst u
  exact x.shift _ _

end Cell

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

