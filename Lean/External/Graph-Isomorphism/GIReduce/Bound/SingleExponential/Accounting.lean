module

public import GIReduce.Bound.Intersection.Driver
public import GITheory.Bound.SingleExponential.Tree

@[expose] public section

/-!
# The ordered tree of a charged faithful program

Every child is a request of the parent dialogue after the fourth-power
test. Its type already includes the proof of the test. The single-exponential
allowance is used for the local calculation at each visited node.
-/

namespace GI.SingleExponential

open GI.Faithful

universe u v

variable {a b e k : ℕ}

variable {Q : Type u} {L : Layout Q} {Reply : Q → Type v}

/-- A price applies to arbitrary answers. The calls are counted with multiplicity. -/
def StepPrice (D : Faithful.Driver L Reply) (a b e k : ℕ) : Prop :=
  ∀ (x : Q) (f : ∀ y : L.Child x, Reply y.val),
    ((D.step x).requests f).length ≤ requestScale L.sc.d ^ a * (L.degree x + 2) ^ b ∧
    (D.step x).localCost f ≤ workScale L.sc.d ^ e * (L.degree x + 2) ^ k

namespace StepPrice

variable {D : Faithful.Driver L Reply} (h : StepPrice D a b e k)

include h

theorem accounting (x : Q) :
    (D.solve x).tree.Branches (requestScale L.sc.d) a b ∧
    (D.solve x).tree.Local (workScale L.sc.d ^ e) k := by
  induction he : L.degree x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have hc (y : L.Child x) := ih (L.degree y.val) (by rw [← he]; exact L.child_lt y) y.val rfl
    obtain ⟨count, price⟩ := h x (D.service x)
    rw [D.solve_eq, Batch.finish, Tree.Branches, Tree.Local]
    constructor
    · refine ⟨by simpa only [List.length_map] using count, fun i => ?_⟩
      rw [List.get_eq_getElem, List.getElem_map]
      let y := ((D.step x).requests (D.service x))[i.val]' (by simpa using i.isLt)
      refine ⟨?_, (hc y).1⟩
      rw [D.degree_eq]
      exact y.property
    · refine ⟨price, fun i => ?_⟩
      rw [List.get_eq_getElem, List.getElem_map]
      exact (hc _).2

theorem cost (x : Q) :
    (D.solve x).tree.cost ≤
      SingleExponentialBudget 1 e (k + 1 + 4 * (2 * (a + b))) (L.degree x) L.sc.d := by
  obtain ⟨hb, hl⟩ := h.accounting x
  simpa only [D.degree_eq] using tree_cost hb hl

theorem stack (x : Q) :
    (D.solve x).tree.Branches L.sc.P 0 (a + b) :=
  machine_branches (h.accounting x).1

end StepPrice
end GI.SingleExponential
