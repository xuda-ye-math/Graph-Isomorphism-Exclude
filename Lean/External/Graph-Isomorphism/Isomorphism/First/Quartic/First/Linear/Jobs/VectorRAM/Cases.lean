module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Solve

@[expose] public section

/-!
# The three origins of a live vector call

A failed zero test certifies the source and target of a comparison.
A probe has identity vectors on a nontrivial operator space. Recursive
pairs need no translation at all.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Serves

variable {a : Invocation U} {ok : Regular.Layers.Source → Prop} (h : Serves a ok)

include h

theorem compare (L : First a.R t hd k) (i : L.Label) (x y : L.Vector i)
    (path : L.reached (e := e) (.compare i x y))
    (hz : a.reached (atFirst L (.compare i x y) path))
    (both : ¬ (x = 0 ∨ y = 0)) :
    let z := atFirst L (.compare i x y) path
    Visible.Displays a.P a.f z
      (L.comparison _ a.I.vector i x y path (a.P.recall (.inr z))) ok := by
  intro z
  unfold GI.Faithful.Ordinary.Frame.Enumeration.Linear.comparison
  apply h.solve hz
  · exact both
  · exact Visible.comparison_word L i x y path
  · exact fun _ => rfl
  exact L.task.comparison_sourced L.frame i L.scope.measure

theorem probe (L : First a.R t hd k) (i : L.Label) (path : L.reached (e := e) (.probe i))
    (hz : a.reached (atFirst L (.probe i) path)) :
    let z := atFirst L (.probe i) path
    Visible.Displays a.P a.f z (L.probe _ a.I.vector i path (a.P.recall (.inr z))) ok := by
  intro z
  unfold GI.Faithful.Ordinary.Frame.Enumeration.Linear.probe
  apply h.solve hz
  · exact Visible.probe_live L i
  · exact Visible.probe_word L i path
  · exact fun _ => rfl
  exact L.task.probe_sourced L.frame i L.scope.measure

theorem recursive (y : VectorJob a.R t e) (hz : a.reached (.inr (.inl y)))
    (src : GI.Vector.Source.Sourced y.frame.action (vectorSize t a.j)) :
    let z : a.X.Job := .inr (.inl y)
    Visible.Displays a.P a.f z (a.I.run z (a.P.recall (.inr z))) ok :=
  h _ hz (Port.recursive y) src

end Serves

end GI.Quartic.Large.Linear.Jobs.VectorRAM
