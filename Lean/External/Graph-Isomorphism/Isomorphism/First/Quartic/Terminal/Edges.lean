module

public import Isomorphism.First.Quartic.Terminal.History

@[expose] public section

/-!
# Endpoints of the subset machine

Before the first iteration only the empty subset has a successful answer.
After the last iteration the full target is at the final address.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Board

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic.Terminal GI.RAM.Formula
open GI.Tables

variable {α : Type} {Γ : Context α} {T : α → Board}

theorem zero_cell (h : ReadBoard Γ T) :
    Word Γ (fun i => (T i).D.wire (Orbit.start (T i).D.S.base)) := by
  have hs := (LabelCells.read_header (D := fun i => (T i).D) h.header).2.2
  exact (First.Quartic.LabelCells.start_word h.p hs).congr
    (fun i => (First.Quartic.LabelCells.start_eq (T i).D.S.base).symm)

theorem zero_entry (U : Board) (j : Fin (2^U.m)) :
    (if j.val = 0 then U.D.wire (Orbit.start U.D.S.base) else [false]) =
      U.D.wire (U.cache 0 (mask j)) := by
  simp only [cache_zero,Label.Frontier.empty,← zero_address,mask_rank]
  split <;> rfl

theorem initial_memo (h : ReadBoard Γ T) :
    Word Γ (fun i => (T i).memo ((T i).cache 0)) := by
  let n := fun i => 2^(T i).m
  let f := fun i (j : Fin (n i)) => (T i).D.wire ((T i).cache 0 (mask j))
  have he : Word (Γ.bindFin n) (fun j => f j.1 j.2) :=
    (Word.iteEq (Num.finIndex Γ n) (Num.const _ 0) ((zero_cell h).liftFin n)
      (Word.bit _ false)).congr (fun j => zero_entry (T j.1) j.2)
  refine (h.count.put.append (Word.tabulateFin h.count (f := f) he)).congr (fun i => ?_)
  rw [memo,vector_eq,List.ofFn_eq_map,List.flatMap_def]

theorem begin_run : Transform base (fun T => decide (0 < T.m) :: T.tape 0) := by
  intro α Γ e h
  have d := readBoard (T := e) h
  exact Run.Scan.flagged (Num.const _ 0) d.m (d.m.put.append (writePair h (initial_memo d)))

theorem end_run : Transform (fun T : Board => T.tape T.m)
    (fun T => T.D.wire (T.task.run T.D.B.f)) := by
  intro α Γ e h
  obtain ⟨hb,hz⟩ := readPair (readNat h).2
  have d := readBoard (T := e) hb
  have hf : Num Γ (fun i => (address (Finset.univ : Finset (Fin (e i).m))).val) :=
    (d.count.sub (Num.const Γ 1)).congr (fun i => (full_address (e i).m).symm)
  apply (First.Listed.Merge.entry_word d.p hz hf).congr
  intro i
  rw [memo_get,full_answer]

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Board
