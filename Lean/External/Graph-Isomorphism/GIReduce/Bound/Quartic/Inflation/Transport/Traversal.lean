module

public import GIReduce.Bound.Quartic.Inflation.Transport.Core
public import GIReduce.Bound.Quartic.Inflation.Transport.Orbit
public import GIReduce.Bound.Layers.Marked

@[expose] public section

/-!
# Exact transport of the capped recursion

The active marks form an ordered copy of a smaller domain. The action
only has to respect the copy on a subgroup containing the initial
solutions. Every successful first half returns a subcoset, which keeps
this invariant for the second half.
-/

namespace GI.Position.Equalizer

open Batches GI.FiniteAlgebra.Transport

variable {G H S X : Type} [Group G] [Group H] [Group S] [DecidableEq X] {q : ℕ}

structure MarkedRestriction (w : S →* Wreath G X) (d : Tables.Subset.Domain X)
    (v : S →* Wreath H (Fin q)) (e : Fin q ↪ X) (K : Subgroup (S × S)) : Prop where
  first (I : Finset (Fin q)) (m : ℕ) :
    d.first (I.map e) m = ((Faithful.Positions.numbers q).first I m).map e
  act (I : Finset (Fin q)) (z : S × S) (hz : z ∈ K) :
    (positions w).act (I.map e) z = ((positions v).act I z).map e

namespace MarkedRestriction

variable {w : S →* Wreath G X} {d : Tables.Subset.Domain X}
    {v : S →* Wreath H (Fin q)} {e : Fin q ↪ X} {K : Subgroup (S × S)}
    (h : MarkedRestriction w d v e K)

omit [DecidableEq X] in
theorem single_map (e : Fin q ↪ X) (I : Finset (Fin q))
    (hs : (I.map e).card = 1) (hi : I.card = 1) :
    Tables.Subset.Domain.single (I.map e) hs = e (Tables.Subset.Domain.single I hi) := by
  apply Finset.singleton_injective
  rw [← Tables.Subset.Domain.single_eq _ hs, ← Finset.map_singleton,
    ← Tables.Subset.Domain.single_eq _ hi]

variable [Fintype X]

include h in
theorem spread_eq (J : Finset (Fin q)) (p : GeneratorCoset (S × S))
    (hk : p.solutions ⊆ K) :
    spread (positions w) (J.map e) p = spread (positions v) J p := by
  apply Sift.SameOrbitTests.spread_eq
  intro g hg r hr
  have ht := Faithful.CompareGraph.holds p hk
  rw [h.act _ _ (ht hg), h.act _ _ (ht hr), (Finset.map_injective e).eq_iff]

def Replays (w : S →* Wreath G X) (e : Fin q ↪ X) (K : Subgroup (S × S))
    (f : Finset X → GeneratorCoset (S × S) → Report (S × S))
    (g : Finset (Fin q) → GeneratorCoset (S × S) → Report (S × S)) (I : Finset (Fin q)) :=
  ∀ p, ready w (I.map e) p → p.solutions ⊆ K → f (I.map e) p = g I p

include h in
theorem split_eq {f : Finset X → GeneratorCoset (S × S) → Report (S × S)}
    {g : Finset (Fin q) → GeneratorCoset (S × S) → Report (S × S)}
    {I J : Finset (Fin q)} (hl : Replays w e K f g J) (hr : Replays w e K f g (I \ J))
    (hc : Correct w f (J.map e)) (p : GeneratorCoset (S × S))
    (hp : ready w (I.map e) p) (hk : p.solutions ⊆ K) :
    split w f (I.map e) (J.map e) p = split v g I J p := by
  rw [split, split, ← h.spread_eq J p hk]
  apply congrArg collect
  apply List.map_congr_left
  intro b hb
  obtain ⟨h₁,h₂⟩ := halves_ready _ _ _ _ hp hb
  have hbK : b.solutions ⊆ K := (spread_subset _ _ _ hb).trans hk
  rw [← Finset.map_sdiff] at h₂
  rw [trial, trial, ← hl b h₁ hbK, ← Finset.map_sdiff]
  unfold thenSolve
  cases he : (f (J.map e) b).answer with
  | none => rfl
  | some c =>
    have hex := hc b h₁
    rw [he] at hex
    have hcb : c.solutions ⊆ b.solutions := fun _ hx => (hex.le hx).1
    dsimp only
    rw [hr c (ready_mono w h₂ hcb) (hcb.trans hbK)]

variable {P : Type} [Fintype P] [DecidableEq P] (R : Domain w P)
    (test : List (S × S) → S × S → Bool) (ok : MembershipSpec test)

include h ok in
theorem bounded_eq (n : ℕ) (I : Finset (Fin q)) (hi : I.card ≤ n) :
    Replays w e K (boundedCompute R d test n)
      (customCompute v (fun i => single R.action (R.anchor (e i))) test n) I := by
  induction n generalizing I with
  | zero => intro p _ _; rfl
  | succ n ih =>
    intro p hp hk
    have he := compact_exact test ok p
    have hready := ready_mono w hp he.le
    have hsub := he.le.trans hk
    rw [boundedCompute, customCompute, boundedStep_eq _ _ _ _ _ hready]
    apply congrArg (reduce test)
    unfold step customStep
    have hcard : (I.map e).card = I.card := Finset.card_map _
    by_cases hz : I.card = 0
    · rw [ite_eq_left (hcard.trans hz), ite_eq_left hz]
    rw [ite_eq_right (mt (hcard.symm.trans ·) hz), ite_eq_right hz]
    by_cases hs : I.card = 1
    · rw [dite_eq_left (hcard.trans hs), dite_eq_left hs, single_map _ _ _ hs]
    rw [dite_eq_right (mt (hcard.symm.trans ·) hs), dite_eq_right hs, h.first, Finset.card_map]
    let J := (Faithful.Positions.numbers q).first I (I.card/2)
    have hj : J ⊆ I := (Faithful.Positions.numbers q).first_subset _ _
    have hm : J.card = I.card/2 :=
      (Faithful.Positions.numbers q).first_card I (by omega)
    have hs' := Finset.card_sdiff_of_subset hj
    have hl : J.card ≤ n := by omega
    have hr : (I \ J).card ≤ n := by omega
    have hc := (bounded_spec R d test ok n (J.map e) ((Finset.card_map _).trans_le hl)).1
    exact h.split_eq (ih J hl) (ih _ hr) hc _ hready hsub

end MarkedRestriction

end GI.Position.Equalizer
