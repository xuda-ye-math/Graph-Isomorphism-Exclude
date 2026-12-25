module

public import Isomorphism.First.Quartic.Terminal.History

@[expose] public section

/-!
# Updating the single-row tape

Save the shared input and the new source index around the call producing
an entire cache. The zero test on this index is the next loop condition.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Board

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula

abbrev Stage := Σ T : Board, Fin T.m

namespace Stage

variable (a : Stage)

def src := a.1.tape a.2.val

def dst := decide (a.2.val+1 < a.1.m) :: a.1.tape (a.2.val+1)

def index := a.1.m - (a.2.val+1)

def saved := Codec.nat.put (index a) ++ a.1.base

def send := pair (saved a) (a.1.step a.2).input

def reply := pair (saved a) (a.1.step a.2).output

theorem prepare : Transform src send := by
  intro α Γ e h
  obtain ⟨hn,rest⟩ := readNat h
  have hb := (readPair rest).1
  have hj : Num Γ (fun i => index (e i)) :=
    (hn.sub (Num.const _ 1)).congr (fun _ => (Nat.sub_sub ..))
  exact writePair (hj.put.append hb) (hj.put.append rest)

theorem finish : Transform reply dst := by
  intro α Γ e h
  obtain ⟨hs,ho⟩ := readPair h
  obtain ⟨hj,hb⟩ := readNat hs
  refine (Run.Scan.flagged (Num.const _ 0) hj (hj.put.append (writePair hb ho))).congr
    (fun i => ?_)
  dsimp only [dst,tape,index]
  rw [cache_next]
  simp only [Nat.sub_pos_iff_lt]

theorem run :
    Run (fun a : Stage => a.1.D.B) src dst (fun a => a.1.requests a.2.val) := by
  have h := Round.run.pull (fun a : Stage => a.1.step a.2)
  have u := ((h.withSuffix saved).after prepare).before finish
  refine u.congr (fun _ => rfl) (fun _ => rfl) ?_
  intro a
  rw [requests,Run.Scan.pad,dite_eq_left a.2.isLt]
  rfl

end Stage

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Board
