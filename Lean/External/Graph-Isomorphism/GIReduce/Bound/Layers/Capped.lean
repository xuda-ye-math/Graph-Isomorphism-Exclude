module

public import GITheory.Bound.Layers.Orbit
public import GIReduce.Position.Equalizer.Intersect

@[expose] public section

/-!
# Equalizer for a small subset of a large position domain

Use at most two to the power of the current subset size rounds for
the subset transversal. All single-point operations still take place
on the given faithful action. No list of all subsets of the ambient
position domain is needed.
-/

namespace GI.Position.Equalizer

open Batches GI.FiniteAlgebra.Transport

universe u v
variable {G X : Type v} {S : Type u} {P : Type*}
  [Group G] [Group S] [DecidableEq X] [Fintype P] [DecidableEq P]
  (w : S →* Wreath G X)

def boundedSpread (I J : Finset X) (p : GeneratorCoset (S × S)) :=
  let R := Sift.stages (positions w) J p.generators (2^I.card)
  let L := Sift.schreierList (positions w) J p.generators R
  R.map fun u => (⟨L,u*p.rep⟩ : GeneratorCoset (S × S))

theorem boundedSpread_eq [Fintype X] {I J : Finset X} {p : GeneratorCoset (S × S)}
    (hp : ready w I p) (hj : J ⊆ I) :
    boundedSpread w I J p = spread (positions w) J p := by
  have h := branch_count w I J p hp hj
  rw [spread,List.length_map] at h
  simp only [boundedSpread,Sift.stages_eq_orbitReps _ _ _ h]
  rfl

variable {w} (R : Domain w P) (d : Tables.Subset.Domain X)
  (test : List (S × S) → S × S → Bool) (ok : MembershipSpec test)

def boundedStep (f : Finset X → GeneratorCoset (S × S) → Report (S × S))
    (I : Finset X) (p : GeneratorCoset (S × S)) : Report (S × S) :=
  if I.card = 0 then ⟨some p,1⟩
  else if h : I.card = 1 then ⟨single R.action (R.anchor (Tables.Subset.Domain.single I h)) p,1⟩
  else
    let J := d.first I (I.card/2)
    collect ((boundedSpread w I J p).map (trial f I J))

def boundedCompute : ℕ → Finset X → GeneratorCoset (S × S) → Report (S × S)
  | 0, _, p => ⟨some (compact test p),1⟩
  | n+1, I, p => reduce test (boundedStep R d (boundedCompute n) I (compact test p))

variable [Fintype X]

theorem boundedStep_eq (f : Finset X → GeneratorCoset (S × S) → Report (S × S))
    (I : Finset X) (p : GeneratorCoset (S × S)) (hp : ready w I p) :
    boundedStep R d f I p = step R d f I p := by
  simp only [boundedStep,step,split,boundedSpread_eq w hp (d.first_subset I (I.card/2))]

include ok in
theorem bounded_spec (n : ℕ) : Certified w (boundedCompute R d test n) n := by
  induction n with
  | zero => exact compute_spec R d test ok 0
  | succ n ih =>
    intro I hi
    have pair (p : GeneratorCoset (S × S)) (hp : ready w I p) :
        answers (boundedCompute R d test (n+1) I p).answer = constrained w I p ∧
        (boundedCompute R d test (n+1) I p).visits ≤ 2^(6*I.card) := by
      have h := compact_exact test ok p
      have hq := ready_mono w hp h.le
      have hs := step_spec R d ih hi _ hq
      rw [boundedCompute,boundedStep_eq _ _ _ _ _ hq,reduce_exact test ok]
      refine ⟨hs.1.trans ?_,hs.2⟩
      rw [constrained,h]
      rfl
    exact ⟨fun p hp => (pair p hp).1,fun p hp => (pair p hp).2⟩

include ok in
omit [Fintype X] in
theorem bounded_short [Finite S] (n : ℕ) (I : Finset X) (p : GeneratorCoset (S × S)) :
    BudgetTest.Short (boundedCompute R d test n I p).answer := by
  cases n with
  | zero =>
    intro a ha
    cases Option.some.inj (show some (compact test p) = some a from ha)
    exact compact_short test ok p
  | succ n => exact reduce_short test ok _

end GI.Position.Equalizer
