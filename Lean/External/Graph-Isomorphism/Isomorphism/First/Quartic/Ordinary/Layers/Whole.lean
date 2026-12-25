module

public import Isomorphism.First.Quartic.Ordinary.Layers.Late
public import GIReduce.Bound.Height.Second.Trace

@[expose] public section

/-!
# The complete ordinary dialogue as one early stage

Replace the first upper request by the direct late computation. The
optional paired request uses the late computation on the original
two-copy frame. These replacements retain the actual answers and
their chronological order, including repeated requests.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Input

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {k b : ℕ} (x : Input) (A : Affine.Solver k) (ha : Affine.Priced A b)
    (fee : ℕ) (f : x.F.Services x.ht x.hd k)

abbrev whole := x.F.layers x.ht x.hd (A x.d x.hd) (ha x.d x.hd) fee
abbrev dispatch := x.F.resolve x.ht x.hd (A x.d x.hd) (ha x.d x.hd) fee

def label (q : x.F.Remaining x.ht x.hd k) : Bits × Bits :=
  (visibleFormat.visibleInput x.m q,visibleFormat.visibleOutput x.m f q)

def early : Flow x false where
  fee := fee
  service := x.F.simulated x.ht x.hd (A x.d x.hd) (ha x.d x.hd) fee f
  trace q := ((x.dispatch A ha fee q).requests f).map (x.label f)
  view := x.visible
  rows := fun _ => rfl

abbrev direct := x.F.directService x.ht x.hd f
abbrev copies (z : GeneratorCoset x.F.Fiber) := x.F.doubleService x.ht x.hd f z

def accurate := ∀ q ∈ (x.whole A ha fee).requests f, q.Good (f q)

theorem trace_eq :
    ((x.whole A ha fee).requests f).map (x.label f) =
      (x.early A ha fee f).calls (x.early A ha fee f).all := by
  erw [whole,Frame.layers_requests,Frame.earlyTrace,Frame.early_requests,List.map_flatMap]
  rfl

theorem result_eq :
    x.j.encodeReply ((x.whole A ha fee).run f) =
      x.j.encodeReply (readFirst x.j
        ((x.early A ha fee f).all.run (x.early A ha fee f).service)) := by
  erw [whole,Frame.layers_run,Frame.early,Query.run_bind]
  rfl

theorem raw_good (h : x.accurate A ha fee f) {q : (x.F.earlyStage x.ht).Job}
    (hq : q ∈ (x.early A ha fee f).path (x.early A ha fee f).all) :
    ∀ r ∈ (x.dispatch A ha fee q).requests f, r.Good (f r) := by
  intro r hr
  apply h r
  erw [whole,Frame.layers_requests,Frame.earlyTrace,Frame.early_requests]
  exact List.mem_flatMap.mpr ⟨q,hq,hr⟩

theorem direct_clean (h : x.accurate A ha fee f) :
    x.Clean A ha fee (x.direct f) := by
  have hk := x.raw_good A ha fee f h (q := .upper) List.mem_cons_self
  unfold dispatch at hk
  rw [Frame.direct_visits,Frame.directVisits] at hk
  exact fun r hr => hk _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem direct_trace :
    (x.early A ha fee f).trace .upper = x.lateScript A ha fee (x.direct f) := by
  change ((x.dispatch A ha fee .upper).requests f).map (x.label f) = _
  rw [dispatch,Frame.direct_visits,Frame.directVisits,List.map_map]
  rfl

theorem direct_answer :
    x.j.encodeReply ((x.early A ha fee f).service .upper) =
      x.lateResult A ha fee (x.direct f) := by
  simp only [early,Frame.simulated,Query.induced]
  erw [Frame.resolve,Query.reindex_run]
  rfl

variable (w : x.Pair) (z : x.Twin false w)

abbrev twin := ((x.stage false).pack w z)

theorem copy_clean (h : x.accurate A ha fee f)
    (hq : Stage.Job.paired (s := x.stage false) w z ∈ (x.early A ha fee f).path (x.early A ha fee f).all) :
    (x.double (x.twin w z)).Clean A ha fee (x.copies f (x.twin w z)) := by
  have hk := x.raw_good A ha fee f h hq
  unfold dispatch at hk
  erw [Frame.double_visits,Frame.doubleVisits] at hk
  exact fun r hr => hk _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem copy_trace :
    (x.early A ha fee f).trace (.paired w z) =
      (x.double (x.twin w z)).lateScript A ha fee (x.copies f (x.twin w z)) := by
  change ((x.dispatch A ha fee (.paired w z)).requests f).map (x.label f) = _
  erw [dispatch,Frame.double_visits,Frame.doubleVisits,List.map_map]
  rfl

theorem copy_answer :
    (x.Second false w z).encodeReply ((x.early A ha fee f).service (.paired w z)) =
      (x.double (x.twin w z)).lateResult A ha fee (x.copies f (x.twin w z)) := by
  simp only [early,Frame.simulated,Query.induced]
  erw [Frame.resolve,Query.reindex_run]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.Layers.Input
