module

public import GIMachine.First.Maximal.Search
public import GIMachine.First.Least.Numbering

@[expose] public section

/-!
# Maximal classes and zero-based parent labels

The compiler receives numerical permutation generators. Its labels
follow the last-occurrence order of the equivalence classes, as in
the ordered quotient used by the domain recursion.
-/

namespace GI.RAM.First.Maximal

open GraphIso GraphIso.Cost Least

def entry (var : Ty → Type) (u : var Least.Input) : Code var Least.Output :=
  .bind (.op1 .fst u) fun n =>
  .bind (.op1 .snd u) fun gs =>
  .bind (.op1 .range n) fun ns =>
  .bind (product ns) fun sq =>
  .bind (letters gs) fun ls =>
  .bind (search sq ns ls) fun r =>
  numbering n ns r

theorem entry_wf {v w : Ty → Type} (a : v Least.Input) (b : w Least.Input) :
    Prog.Wf true [⟨Least.Input,a,b⟩] (entry v a) (entry w b) := by
  refine .bind (.prim _ (.cons (List.Mem.head _) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind ?_ fun _ _ =>
    .bind (letters_wf (by simp)) fun _ _ =>
    .bind (search_wf (by simp) (by simp) (List.Mem.head _)) fun _ _ =>
    numbering_wf (by simp) (by simp) (List.Mem.head _)
  unfold product backward GraphIso.Programs.mapList
  prog_wf

def bill (n g : ℕ) := 2+gridCost n+(7*g+3)+searchCost n g+numberCost n

theorem bill_bound (n g : ℕ) : bill n g ≤ Least.size n g ^ 12 := by
  unfold bill gridCost searchCost mergeCost trialCost seedCost completeCost rejectCost
    passCost acceptCost numberCost distinctCost locateCost readCost Least.size
  ring_nf
  omega

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n))
    (gs : List G) (r : Setoid (Fin n)) [DecidableRel r.r]
    (he : ∀ x y, (x,y) ∈ GI.Blocks.search ρ (List.finRange n) gs ↔ r x y)

def parent (i : Fin n) := (Tables.BlockIndex.index r i).val

def output : Least.Output.denote := (Tables.BlockIndex.count r,Array.ofFn (parent r))

theorem count_le : Tables.BlockIndex.count r ≤ n :=
  (leaders_length r).symm.le.trans (leaders_bound r)

theorem parent_lt (i : Fin n) : parent r i < n :=
  lt_of_lt_of_le (Tables.BlockIndex.index r i).isLt (count_le r)

include he in
theorem entry_run : Check (entry Ty.denote (Least.input ρ gs)) (output r) (bill n gs.length) := by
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
    run_step (search_run ρ gs)
    exact numbering_run r _ he
  case hc =>
    simp only [Prim.cost,Args.head_cons,Prim.eval,Least.input,bill,gridCost,Nat.mul_add]
    omega

end GI.RAM.First.Maximal
