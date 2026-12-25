module

public import GIReduce.Position.Equalizer.Report
public import GIReduce.Position.Equalizer.Anchor
public import GITheory.Table.Subset.Domain

@[expose] public section

/-!
# Combining the two halves

Solving the first half leaves a subcoset of the current branch.
The subgroup of that coset still preserves the second half. Hence
the second recursive call has the required hypothesis automatically.
-/

namespace GI.Position.Equalizer

open Batches GI.FiniteAlgebra.Transport

universe u v
variable {G X : Type v} {S : Type u} [Group G] [Group S] (w : S →* Wreath G X)
  [Fintype X] [DecidableEq X]
  (f : Finset X → GeneratorCoset (S × S) → Report (S × S))
  (I J : Finset X) (p : GeneratorCoset (S × S))

def Correct := ∀ q, ready w I q → answers (f I q).answer = constrained w I q

def trial := thenSolve (f J p) (f (I \ J))

def split := collect ((spread (positions w) J p).map (trial f I J))

omit [Fintype X] in
theorem trial_exact (hj : J ⊆ I) (hl : Correct w f J) (hr : Correct w f (I \ J))
    (hp : ready w J p) (hp' : ready w (I \ J) p) :
    answers (trial f I J p).answer = constrained w I p := by
  have he := hl p hp
  unfold trial thenSolve
  cases hv : (f J p).answer with
  | none =>
    rw [hv] at he
    change (∅ : Set _) = constrained w J p at he
    refine Set.eq_empty_of_forall_notMem (s := constrained w I p) ?_ |>.symm
    rintro x ⟨hx,ha⟩
    exact (Set.notMem_empty x) (he.symm ▸ (show x ∈ constrained w J p from
      ⟨hx,(WreathAction.slots w).lock_anti hj ha⟩))
  | some q =>
    rw [hv] at he
    change q.solutions = constrained w J p at he
    have hq : ready w (I \ J) q := ready_mono w hp' (fun _ h => (he.le h).1)
    change answers (f (I \ J) q).answer = _
    rw [hr q hq]
    ext x
    change x ∈ q.solutions ∧ agrees w (I \ J) x ↔ x ∈ p.solutions ∧ agrees w I x
    have h := union w (I := J) (J := I \ J) x
    rw [Finset.union_sdiff_of_subset hj] at h
    rw [he,h]
    exact and_assoc

theorem split_exact (hj : J ⊆ I) (hl : Correct w f J) (hr : Correct w f (I \ J))
    (hp : ready w I p) :
    answers (split w f I J p).answer = constrained w I p := by
  apply collect_exact _ _ (closed w hp)
  intro x
  constructor
  · rintro ⟨r,hr',hx⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr'
    obtain ⟨h₁,h₂⟩ := halves_ready w I J p hp hq
    rw [trial_exact w f I J q hj hl hr h₁ h₂] at hx
    exact ⟨spread_subset _ _ _ hq hx.1,hx.2⟩
  · rintro ⟨hx,ha⟩
    obtain ⟨q,hq,hx⟩ := spread_covers (positions w) J p hx
    obtain ⟨h₁,h₂⟩ := halves_ready w I J p hp hq
    refine ⟨trial f I J q,List.mem_map_of_mem hq,?_⟩
    rw [trial_exact w f I J q hj hl hr h₁ h₂]
    exact ⟨hx,ha⟩

end GI.Position.Equalizer
