module

public import Isomorphism.Controller.Cell
public import Isomorphism.Controller.Scan

@[expose] public section

/-!
# The complete double scan

Every level has exactly n iterations. A successful map per source
component suffices by the exchange argument. Negative instances may
leave vertices unassigned, which the final pass detects.
-/

namespace GI.Graph.Greedy

open RAM RAM.GraphControl

variable {n A k : ℕ} {G H : SimpleGraph (Fin n)} {r t : Rows n}
  {ctx : Interface} {body : Block}

def across (body : Block) : Block := scan 3 (cell body)
def traversal (body : Block) : Block := scan 9 (across body)

theorem across_run (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k)
    (hr : Presents r G) (ht : Presents t H) (ha : 0 < actualDegree r t)
    {f : StringSolver (internalDegree r t)} (hf : Compressed f) :
    Iteration (ctx.port f) 9 (across body) (base ctx.degree r t (G := G) (H := H))
      (Settled r) (rowBudget r t) (tableFee n (cellFee A k n)) := by
  intro p hp a
  have inner : Iteration (ctx.port f) 3 (cell body) (row ctx.degree r t a (G := G) (H := H))
      (fun q b => Excluded r q a b) (grant r t a) (cellFee A k n) :=
    fun _ hq => cell_run hd solver hr ht ha hf hq a
  obtain ⟨q,ext,hq,done,run⟩ := scan_run (key := 3) (layout := row ctx.degree r t a)
    (done := fun q b => Excluded r q a b) (by decide) (fun _ => row_empty hd (by decide))
    (fun _ => rfl) (fun _ => row_empty hd (by decide))
    (fun ex e => ex.mono e) inner p hp
  exact ⟨q,ext,hq,settled_row hq done,run⟩

theorem traversal_run (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k)
    (hr : Presents r G) (ht : Presents t H) (ha : 0 < actualDegree r t)
    {f : StringSolver (internalDegree r t)} (hf : Compressed f) :
    ∃ q : Matching G H, (∀ a, Settled r q a) ∧
      ExecutesAt G H (ctx.port f) (traversal body)
        (base ctx.degree r t (Matching.empty G H)) (base ctx.degree r t q)
        (tableFee n (tableFee n (cellFee A k n))) (budget r t) := by
  obtain ⟨q,_,_,done,run⟩ := scan_run (key := 9) (layout := base ctx.degree r t)
    (done := Settled r) (by decide) (fun _ => base_empty hd (by decide))
    (fun _ => rfl) (fun _ => base_empty hd (by decide))
    (fun ex e => ex.mono e) (across_run hd solver hr ht ha hf)
    (Matching.empty G H) Matching.empty_viable
  exact ⟨q,done,run⟩

def compare (body : Block) : Block :=
  .seq (.basic prepareRoots) (.seq (.basic blank)
    (.seq (traversal body) (.basic GraphControl.verdict)))

def comparisonFee (A k n : ℕ) :=
  1 + 3073*(n+2)^8 + (1 + blankFee n +
    (1 + tableFee n (tableFee n (cellFee A k n)) + verdictFee n))

theorem compare_run (hd : 31 ≤ ctx.degree) (solver : Rooted.Solves ctx body A k)
    (hr : Presents r G) (ht : Presents t H) (ha : 0 < actualDegree r t)
    {f : StringSolver (internalDegree r t)} (hf : Compressed f) :
    ∃ s : State, ∃ answer, Correct G H answer ∧ s.reg 1 = (Codec.answer n).put answer ∧
      ExecutesAt G H (ctx.port f) (compare body) (tables ctx.degree r t) s
        (comparisonFee A k n) (budget r t) := by
  obtain ⟨q,done,run⟩ := traversal_run hd solver hr ht ha hf
  obtain ⟨answer,ok,out⟩ := base_verdict hd hr done
  have blank : RunsTo GraphControl.blank (anchored ctx.degree r t)
      (base ctx.degree r t (Matching.empty G H)) (blankFee n) :=
    blank_run hd hr ht
  have prep := prepareRoots_run (deg := ctx.degree) (by omega) hr ht
  have e := (ExecutesAt.basic prep).seq ((ExecutesAt.basic blank).seq (run.seq (.basic out)))
  exact ⟨_,answer,ok,State.set_here ..,e.mono le_rfl (by omega)⟩

end GI.Graph.Greedy
