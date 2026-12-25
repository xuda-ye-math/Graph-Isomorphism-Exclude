module

public import Isomorphism.LogSquared.ProjectionRAM.ModuleData

@[expose] public section

/-! # Translate the affine coset and replay the compressed elementary step -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
open GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine (Call Valid)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
namespace ModuleStep
attribute [local instance] Call.v
variable {K : GI.LogSquared.Cyclic.Block}
open GI.Quartic.Large.Linear.Engine.Affine (model index arg input inside fixed_one)
variable {y : ∀ i, Site (q i)} (v : ∀ i, (y i).B.VectorLayer (y i).U)
    (h : Site.Read Γ y)
include h

namespace Routine
variable (R : Routine K j)

theorem unpack (z : Word Γ (fun i => (R.solved (y i) (v i)).output)) :
    Word Γ (fun i => (R.step (y i) (v i)).answer) := by
  let t := fun i => (q i).x.t
  let c := fun i => call (y i) (v i)
  have a := h.given.given
  have m := Engine.Pairs.points (fun i => (q i).x) a.n
  have p := GI.RAM.First.Quartic.Inflation.Solvable.shift
    (fun i => Wreath.square (t i).faithful)
    (fun i => (listGroup (c i).a.generators).subtype) (fun i => (c i).a.rep)
    (fun i => (R.solved (y i) (v i)).value.answer) (m.add m) (saved v h) z
  have w := GI.RAM.QuarticProjection.Listed.Merge.shorten (fun i => model (q i).x)
    (fun i => R.answer (y i) (v i)) m p
  apply (Engine.Pairs.convert (fun i => (q i).x)
    (fun i => (R.step (y i) (v i)).out.data) a.n).mpr
  exact (h.full.iteTop w (Word.bit Γ false)).congr fun i => R.restore (y i) (v i)

theorem code : Plays Γ (fun i => (R.step (y i) (v i)).log)
    (fun i => (R.step (y i) (v i)).answer) := by
  let c := fun i => call (y i) (v i)
  apply Plays.finish (R.play (fun i => (c i).problem) (fun i => origin (c i)) (prepare v h))
  intro β f w
  exact R.unpack (fun i => v (f i)) (h.reindex f) w

omit h in
def elementary : Site.Elementary K j :=
  ⟨R.l,R.a,R.b,fun {_} u r => R.step u r,fun _ r a => R.code r a,fun {_} u r => R.bill u r⟩

end Routine
end ModuleStep

end GI.LogSquared.ProjectionRAM
end
