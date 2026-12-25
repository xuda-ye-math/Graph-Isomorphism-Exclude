module

public import GIMachine.Quartic.Solvable.Branch.Gather

@[expose] public section

/-!
# Exact output of a branch of the transport engine

Each child is evaluated on the subgroup. Its local answer describes
the shifted target set, so the return word of the branch consists
of the ambient merge of the shifted local answers.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Branch

open Formula Image
open GI.FiniteAlgebra.Dispatch (Result)

theorem branch_answer (F : Frame) (s : List F.N.G) {cap extra b : ℕ}
    (hi : (listGroup s).index ≤ cap) {S : Set F.N.G} (hc : TernaryClosed S)
    (solve : ∀ w : F.N.G, Result {g : listGroup s | g.val * w ∈ S} extra b) :
    (F.N.branch s hi hc solve).answer =
      GeneratorCoset.merge ((reps F s cap).map (lifted F s (fun w => (solve w).answer))) := by
  change GeneratorCoset.merge
    (((reps F s cap).map (Result.collect (listGroup s) solve)).map Prod.fst) = _
  rw [List.map_map]
  rfl

variable {α : Type} {Γ : Context α} {F : α → Frame} {s : ∀ a, List (F a).N.G}
    {cap extra b : α → ℕ} {S : ∀ a, Set (F a).N.G}

theorem branch (h : Data Γ F) (hs : PermList Γ (fun a => (s a).map (F a).act))
    (hb : Num Γ cap) (hi : ∀ a, (listGroup (s a)).index ≤ cap a)
    (hc : ∀ a, TernaryClosed (S a))
    (solve : ∀ a (w : (F a).N.G), Result {g : listGroup (s a) | g.val * w ∈ S a} (extra a) (b a))
    (hz : Word Γ (fun a => batch (F a) (s a) (reps (F a) (s a) (cap a))
      (fun w => (solve a w).answer))) :
    Word Γ (fun a => reply (F a).act ((F a).N.branch (s a) (hi a) (hc a) (solve a)).answer) := by
  let ws := fun a => reps (F a) (s a) (cap a)
  have hw := representatives (s := s) h hs hb hi
  apply (gather (F := F) (s := s) (ws := ws) (fun a w => (solve a w).answer)
    h.degree hw hz).congr
  intro a
  rw [branch_answer (F a) (s a) (hi a) (hc a) (solve a)]

end GI.RAM.First.Quartic.Inflation.Solvable.Branch
