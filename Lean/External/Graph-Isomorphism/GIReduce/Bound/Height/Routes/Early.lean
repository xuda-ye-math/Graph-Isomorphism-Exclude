module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Height.Routes.Upper

@[expose] public section

/-!
# Implementing the early projected intersection

Only unfinished restoration tasks are sent back to the ordinary
service. Each one has smaller rank. Both projections together spend
at most twice the classified row mass, even on arbitrary replies.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Route

open GI.Simple GI.Bound

variable {d a k : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact}
    {hd : 5 ≤ d} {c : Rules} {r : Tables.Rates}
    (ord : ExceptionalOrder.{0} d a) (models : GI.CFSG.Factors)
    (T : Tables.Reduction r d) (hT : T.Correct) (hp : T.Priced)
    (U : Stage.Resources a r c j) (recursiveCalls : F.Recalls ht hd k c)
    (w : GeneratorCoset (j.cover.group × j.cover.group))

def restore (q : (F.earlyStage ht).Child w hd) : F.ShortProgram c q.val.Reply :=
  recursiveCalls (.ordinary (.restore w q))

def earlyVisits (f : F.ShortAnswers c) : List (F.Pending ht hd k) :=
  ((F.earlyStage ht).callbacks w ord hd T U (restore recursiveCalls w) f).map
    (fun q => .ordinary (.restore w q))

def early : Route a r recursiveCalls
    (Remaining.rows (F := F) (ht := ht) (hd := hd) (k := k) w).Reply
    (Remaining.rows (F := F) (ht := ht) (hd := hd) (k := k) w).Good
    (0 + 2*(20480*F.activeMass false)) 0 where
  program := (F.earlyStage ht).rowsQuery w ord hd T U (restore recursiveCalls w)
  visits := earlyVisits ord T U recursiveCalls w
  valid f hf hr := by
    apply (F.earlyStage ht).rows_exact w ord hd T U (restore recursiveCalls w) f hT hp hf
    intro q hq
    exact hr (.ordinary (.restore w q)) (List.mem_map.mpr ⟨q,hq,rfl⟩)
  count f := by
    rw [earlyVisits,List.length_map]
    exact (F.earlyStage ht).callback_count w ord hd T U (restore recursiveCalls w) f
  charge f := by
    rw [earlyVisits,List.map_map,zero_add]
    exact (F.earlyStage ht).callback_mass w ord hd T U (restore recursiveCalls w) f models
  equations _ := by simp [earlyVisits,Function.comp_def,Pending.equations]
  work f := by
    rw [earlyVisits,List.map_map]
    exact ((F.earlyStage ht).rows_bound w ord hd T U (restore recursiveCalls w) f hp).1
  calls f := by
    rw [earlyVisits,List.map_map]
    exact ((F.earlyStage ht).rows_bound w ord hd T U (restore recursiveCalls w) f hp).2

end GI.Faithful.Ordinary.Frame.Route
