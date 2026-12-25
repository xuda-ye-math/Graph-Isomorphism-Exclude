module

public import GIReduce.Bound.Intersection.Driver
public import GITheory.Bound.Quartic.Tree

@[expose] public section

/-!
# The quartic recursion on the existing stack layout

The stack needs a proof that each child is smaller. Every edge passing
the larger threshold supplies the original proof field. Prices and
branch counts below use the stronger test on each issued request.
-/

namespace GI.Quartic

open GI.Faithful

universe u v

variable {d a b e k s m : ℕ}

theorem original_threshold (hd : 5 ≤ d) : (Scales.mk d).P ≤ requestScale d :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left
    (Nat.clog_le_of_le_pow (degree_pow hd)) _)

theorem original_edge (hd : 5 ≤ d) (h : route (requestScale d) s m = .recurse) :
    route (Scales.mk d).P s m = .recurse := by
  obtain ⟨hs, hp, hm⟩ := recurse_iff.mp h
  exact recurse_iff.mpr ⟨hs, (original_threshold hd).trans_lt hp, hm⟩

/-- For the original stack execution theorem, move the entire branching
factor into the size exponent. This works only at a nonempty node,
where at least one accepted child witnesses the strengthened threshold. -/
theorem machine_branches (hd : 5 ≤ d) {t : Tree} (h : t.Branches (requestScale d) a b) :
    t.Branches (Scales.mk d).P 0 (a + b) := by
  induction t with
  | node s w n f ih =>
    rw [Tree.Branches] at h ⊢
    refine ⟨?_,fun i => ⟨original_edge hd (h.2 i).1, ih i (h.2 i).2⟩⟩
    by_cases hn : n = 0
    · rw [hn]; exact Nat.zero_le _
    have hp := (recurse_iff.mp (h.2 ⟨0,Nat.pos_of_ne_zero hn⟩).1).2.1
    rw [Nat.pow_zero,Nat.one_mul,Nat.pow_add]
    exact h.1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.le _))

variable {Q : Type u} {L : Layout Q} {Reply : Q → Type v}

/-- A price applies to arbitrary answers. The last clause is checked on
the list actually issued by the adaptive dialogue for those answers. -/
def StepPrice (D : Faithful.Driver L Reply) (a b e k : ℕ) : Prop :=
  ∀ (x : Q) (f : ∀ y : L.Child x, Reply y.val),
    ((D.step x).requests f).length ≤ requestScale L.sc.d ^ a * (L.degree x + 2) ^ b ∧
    (D.step x).localCost f ≤ workScale L.sc.d ^ e * (L.degree x + 2) ^ k ∧
    ∀ y ∈ (D.step x).requests f,
      route (requestScale L.sc.d) (L.degree x) (L.degree y.val) = .recurse

namespace StepPrice

variable {D : Faithful.Driver L Reply} (h : StepPrice D a b e k)

include h

theorem accounting (x : Q) :
    (D.solve x).tree.Branches (requestScale L.sc.d) a b ∧
    (D.solve x).tree.Local (workScale L.sc.d ^ e) k := by
  induction he : L.degree x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have hc (y : L.Child x) := ih (L.degree y.val) (by rw [← he]; exact L.child_lt y) y.val rfl
    obtain ⟨count, price, accepted⟩ := h x (D.service x)
    rw [D.solve_eq, Batch.finish, Tree.Branches, Tree.Local]
    constructor
    · refine ⟨by simpa only [List.length_map] using count, fun i => ?_⟩
      rw [List.get_eq_getElem, List.getElem_map]
      let y := ((D.step x).requests (D.service x))[i.val]' (by simpa using i.isLt)
      refine ⟨?_, (hc y).1⟩
      rw [D.degree_eq]
      exact accepted y (List.getElem_mem _)
    · refine ⟨price, fun i => ?_⟩
      rw [List.get_eq_getElem, List.getElem_map]
      exact (hc _).2

theorem cost (x : Q) :
    (D.solve x).tree.cost ≤
      QuarticBudget 1 e (k + 1 + 4 * (2 * (a + b))) (L.degree x) L.sc.d := by
  obtain ⟨hb, hl⟩ := h.accounting x
  simpa only [D.degree_eq] using tree_cost hb hl

theorem stack (hd : 5 ≤ L.sc.d) (x : Q) :
    (D.solve x).tree.Branches L.sc.P 0 (a + b) :=
  machine_branches hd (h.accounting x).1

end StepPrice
end GI.Quartic
