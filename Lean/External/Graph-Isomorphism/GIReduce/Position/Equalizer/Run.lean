module

public import GIReduce.Position.Equalizer.Visits

@[expose] public section

/-!
# Recursive equalizer on a list of positions

The depth parameter is initialized to the number of positions. The
only membership tests are for subgroups of the product, on the same
two copies of the faithful domain at every recursive call.
-/

namespace GI.Position.Equalizer

open Batches GI.FiniteAlgebra.Transport

universe u v
variable {G X : Type v} {S : Type u} {P : Type*}
  [Group G] [Group S] [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
  {w : S →* Wreath G X} (R : Domain w P) (d : Tables.Subset.Domain X)
  (test : List (S × S) → S × S → Bool) (ok : MembershipSpec test)

def step (f : Finset X → GeneratorCoset (S × S) → Report (S × S))
    (I : Finset X) (p : GeneratorCoset (S × S)) : Report (S × S) :=
  if I.card = 0 then ⟨some p,1⟩
  else if h : I.card = 1 then ⟨single R.action (R.anchor (Tables.Subset.Domain.single I h)) p,1⟩
  else split w f I (d.first I (I.card/2)) p

def compute : ℕ → Finset X → GeneratorCoset (S × S) → Report (S × S)
  | 0, _, p => ⟨some (compact test p),1⟩
  | n+1, I, p => reduce test (step R d (compute n) I (compact test p))

def Certified (w : S →* Wreath G X) (f : Finset X → GeneratorCoset (S × S) → Report (S × S))
    (n : ℕ) := ∀ I : Finset X, I.card ≤ n → Correct w f I ∧ Counted w f I

omit [Fintype X] [DecidableEq X] in
theorem empty (p : GeneratorCoset (S × S)) :
    constrained w ∅ p = p.solutions := by
  ext x
  simp [constrained,agrees,Slots.mem_lock]

theorem step_spec {f : Finset X → GeneratorCoset (S × S) → Report (S × S)}
    {n : ℕ} (h : Certified w f n) {I : Finset X} (hi : I.card ≤ n+1)
    (p : GeneratorCoset (S × S)) (hp : ready w I p) :
    answers (step R d f I p).answer = constrained w I p ∧
      (step R d f I p).visits ≤ 2^(6*I.card) := by
  unfold step
  split
  next he =>
    rw [Finset.card_eq_zero.mp he,empty]
    exact ⟨rfl,Nat.one_le_pow _ _ (by decide)⟩
  next he =>
    split
    next hs =>
      refine ⟨?_,Nat.one_le_pow _ _ (by decide)⟩
      have hl := Tables.Subset.Domain.single_eq I hs
      have hq := single_correct p R _ (hl ▸ hp : ready w {Tables.Subset.Domain.single I hs} p)
      exact hq.trans (congrArg (fun B => constrained w B p) hl.symm)
    next hs =>
      let J := d.first I (I.card/2)
      have hj : J ⊆ I := d.first_subset _ _
      have hm : J.card = I.card/2 := d.first_card I (by omega)
      have hk : (I \ J).card = I.card-J.card := Finset.card_sdiff_of_subset hj
      obtain ⟨hl,cl⟩ := h J (by omega)
      obtain ⟨hr,cr⟩ := h (I \ J) (by omega)
      exact ⟨split_exact w f I J p hj hl hr hp,
        split_visits w f I J p (by omega) hj hm hl cl cr hp⟩

end GI.Position.Equalizer
