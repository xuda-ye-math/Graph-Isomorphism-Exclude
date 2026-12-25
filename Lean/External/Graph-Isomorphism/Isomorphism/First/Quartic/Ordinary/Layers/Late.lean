module

public import Isomorphism.First.Quartic.Ordinary.Layers.Scene

@[expose] public section

/-!
# The late trace separates into a perfect stage and an affine section

The decomposition uses the actual answer function. In particular,
the affine requests depend on the pairs returned by the first part.
No alternative choices of representatives are made on the wire.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Input

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {k b : ℕ} (x : Input) (A : Affine.Solver k) (ha : Affine.Priced A b)
    (fee : ℕ) (f : x.Late k)

abbrev pass := x.F.late x.ht x.hd (A x.d x.hd) (ha x.d x.hd) fee
abbrev lateScript := ((x.pass A ha fee).requests f).map (x.lateLabel f)
abbrev lateResult := x.j.encodeReply ((x.pass A ha fee).run f)
abbrev suffix := x.F.affineAnswers x.ht x.hd f
abbrev pairs := (x.late fee f).all.run (x.late fee f).service
abbrev series := Affine.tree A ha x (x.pairs fee f)

def Clean := ∀ q ∈ (x.pass A ha fee).requests f, q.Good (f q)

theorem entry : x.F.lateInput x.ht x.hd fee f = singlePairs x.j x.hd (x.pairs fee f) := by
  erw [Frame.lateInput,Frame.latePairs,Query.run_bind]
  rfl

theorem continuation :
    x.F.affineTree x.ht x.hd (A x.d x.hd) (ha x.d x.hd) fee f = x.series A ha fee f := by
  rw [Frame.affineTree,x.entry]
  rfl

theorem split :
    x.lateScript A ha fee f =
      (x.late fee f).calls (x.late fee f).all ++
        ((x.series A ha fee f).requests (x.suffix f)).map (Affine.request x (x.suffix f)) := by
  erw [lateScript,pass,Frame.late_requests,Frame.lateTrace,
    x.F.latePairs_requests x.ht x.hd fee (x.F.layerAnswers x.ht x.hd f),
    Frame.affineTrace,x.continuation A ha fee f,List.map_append,List.map_map,List.map_map]
  congr 1
  · rw [List.map_eq_flatMap]
    rfl

theorem answer_eq :
    x.lateResult A ha fee f = x.j.encodeReply
      (upperReply x.j x.hd ((x.series A ha fee f).run (x.suffix f)) (x.F.partSlice (some false))) := by
  rw [lateResult,pass,Frame.late_run,x.continuation A ha fee f]

theorem correct (h : x.Clean A ha fee f) :
    x.sample.t.Valid x.F.leftover (singlePairs x.j x.hd (x.pairs fee f)) := by
  rw [← x.entry fee f]
  apply x.F.latePairs_valid
  intro q hq
  unfold Clean pass at h
  rw [Frame.late_requests] at h
  exact h (.layer q) (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩))

theorem short :
    x.sample.t.ShortList (singlePairs x.j x.hd (x.pairs fee f)) := by
  rw [← x.entry fee f]
  exact x.F.latePairs_short _ _ _ _

theorem ready (h : x.Clean A ha fee f) :
    Affine.Good x (x.suffix f) ((x.series A ha fee f).requests (x.suffix f)) := by
  intro q hq
  unfold Clean pass at h
  rw [Frame.late_requests,Frame.affineTrace,x.continuation A ha fee f] at h
  exact h (.affine q) (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))

end GI.Quartic.OrdinaryRAM.Regular.Layers.Input
