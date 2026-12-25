module

public import GIMachine.First.Least.Choose
public import GIMachine.First.Least.Numbering

@[expose] public section

/-!
# Deterministic parent map of one least layer

All seed closures are computed in the fixed numerical action. The
minimum is selected using the exact pair order and ties are stable.
The final backward scans recover the class numbering used in the
logical hierarchy, including the order of last occurrences.
-/

namespace GI.RAM.First.Least

open GraphIso GraphIso.Cost

def entry (var : Ty → Type) (u : var Input) : Code var Output :=
  .bind (.op1 .fst u) fun n =>
  .bind (.op1 .snd u) fun gs =>
  .bind (.op1 .range n) fun ns =>
  .bind (product ns) fun sq =>
  .bind (letters gs) fun ls =>
  .bind (choose sq ns ls) fun r =>
  numbering n ns r

theorem entry_wf {v w : Ty → Type} (a : v Input) (b : w Input) :
    Prog.Wf true [⟨Input,a,b⟩] (entry v a) (entry w b) := by
  refine .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind ?_ fun _ _ =>
    .bind (letters_wf (by simp)) fun _ _ =>
    .bind (choose_wf (by simp) (by simp) (List.Mem.head _)) fun _ _ =>
    numbering_wf (by simp) (by simp) (List.Mem.head _)
  unfold product backward GraphIso.Programs.mapList
  prog_wf

def bill (n g : ℕ) := 2+gridCost n+(7*g+3)+chooseCost n g+numberCost n

theorem bill_bound (n g : ℕ) : bill n g ≤ size n g ^ 10 := by
  unfold bill gridCost chooseCost contestCost closeCost passCost acceptCost numberCost
    distinctCost locateCost readCost size
  ring_nf
  omega

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n))
  (gs : List G) (hg : listGroup gs = ⊤) (hn : 2 ≤ n)

theorem entry_run :
    Check (entry Ty.denote (input ρ gs)) (output ρ gs hg hn) (bill n gs.length) := by
  have hs := product_run (List.finRange n)
  rw [points,List.length_finRange] at hs
  apply RunsWithin.mono
  case h =>
    unfold entry
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step hs
    run_step (letters_run ρ gs)
    run_step (choose_run ρ gs hn)
    exact numbering_run (Tables.Least.relation ρ gs hn) (selected ρ gs hn) (fun _ _ => Iff.rfl)
  case hc =>
    simp only [Prim.cost,Args.head_cons,Prim.eval,input,bill,gridCost,Nat.mul_add]
    omega

def solver : Solver where
  entry := entry
  entry_wf := entry_wf
  k := 10
  run := by
    intro G _ n ρ gs hg hn
    obtain ⟨tr,hr,hk,_⟩ := entry_run ρ gs hg hn
    rw [Trace.cost_empty] at hk
    exact ⟨tr,hr,hk.trans (bill_bound _ _)⟩

end GI.RAM.First.Least
