module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Action
public import GIReduce.Position.Equalizer.Intersect

@[expose] public section

/-!
# Exact transport of the uncapped intersection traversal

Both computations select the same singleton and take the same
ordered first half. In the second half the usual readiness invariant
is inherited from the answer to the first one. This compares whole
reports rather than only their solution sets.
-/

noncomputable section

namespace GI.Position.Equalizer.Ordered

open GI.Position.Batches GI.Faithful GI.FiniteAlgebra.Transport

variable {G S X P : Type} [Group G] [Group S] [Fintype X] [DecidableEq X]
    (w : S →* Wreath G X) (d : Tables.Subset.Domain X)

variable [Fintype P] [DecidableEq P] {w} (R : Domain w P)

theorem compute_eq (test : List (S × S) → S × S → Bool) (ok : MembershipSpec test)
    (n : ℕ) (I : Finset (Fin (Fintype.card X))) (hi : I.card ≤ n) :
    MarkedRestriction.Replays w (slot d) ⊤ (compute R d test n)
      (compute (domain d R) (Positions.numbers (Fintype.card X)) test n) I := by
  induction n generalizing I with
  | zero => intro p _ _; rfl
  | succ n ih =>
    intro p hp hk
    have he := compact_exact test ok p
    have hr := ready_mono w hp he.le
    have ht := he.le.trans hk
    rw [compute,compute]
    apply congrArg (reduce test)
    unfold step
    have hcard : (I.map (slot d)).card = I.card := Finset.card_map _
    by_cases hz : I.card = 0
    · rw [ite_eq_left (hcard.trans hz),ite_eq_left hz]
    rw [ite_eq_right (mt (hcard.symm.trans ·) hz),ite_eq_right hz]
    by_cases hs : I.card = 1
    · rw [dite_eq_left (hcard.trans hs),dite_eq_left hs,MarkedRestriction.single_map _ _ _ hs]
      rfl
    rw [dite_eq_right (mt (hcard.symm.trans ·) hs),dite_eq_right hs,first,Finset.card_map]
    let J := (Positions.numbers (Fintype.card X)).first I (I.card/2)
    have hj : J ⊆ I := (Positions.numbers _).first_subset _ _
    have hm : J.card = I.card/2 := (Positions.numbers _).first_card I (by omega)
    have hk := Finset.card_sdiff_of_subset hj
    have hl : J.card ≤ n := by omega
    have hu : (I \ J).card ≤ n := by omega
    have hc := (compute_spec R d test ok n (J.map (slot d)) ((Finset.card_map _).trans_le hl)).1
    exact (restriction w d).split_eq (ih J hl) (ih _ hu) hc _ hr ht

variable [DecidableEq S]

theorem root (p : GeneratorCoset (S × S)) :
    compute R d (member R) (Fintype.card X) Finset.univ p =
      compute (domain d R) (Positions.numbers (Fintype.card X)) (member (domain d R))
        (Fintype.card X) Finset.univ p := by
  have h := compute_eq d R (member R) (member_spec R) (Fintype.card X) Finset.univ
    (by simp) p
  rw [whole] at h
  exact h (root_ready w p) (fun _ _ => Subgroup.mem_top _)

end GI.Position.Equalizer.Ordered

