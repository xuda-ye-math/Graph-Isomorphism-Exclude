module

public import GIMachine.First.Affine.Chart.Locate.Frame
public import GIMachine.First.Atom.Probe.Orbit

@[expose] public section

/-!
# Space bound for an arbitrary number of candidate steps

A proper descent retains the permutation degree, decreases the
letter bound and replaces the generator list by a compressed list.
The wire size bound includes the original list for stationary states.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate.Frame

open Formula Atom GI.Service

variable (f : Frame)

theorem child_length (h : f.Big) : (f.child h).s.length ≤ f.v.n ^ 2 := by
  change (fullList _ (f.second h).gens (f.second h).generated).length ≤ _
  rw [fullList,liftList_length,← f.v.size]
  exact (f.second h).length

theorem same_degree : f.advance.v.n = f.v.n := by
  rw [advance]
  split <;> rfl

theorem unchanged (k : ℕ) : (advance^[k] f).v.n = f.v.n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',same_degree,ih]

theorem budget (k : ℕ) :
    (advance^[k] f).d ≤ f.d ∧ (advance^[k] f).s.length ≤ f.s.length + f.v.n ^ 2 := by
  induction k with
  | zero => exact ⟨le_rfl,Nat.le_add_right _ _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',advance]
    by_cases h : (advance^[k] f).Big
    · rw [dite_eq_left h]
      have hl := (advance^[k] f).child_length h
      rw [unchanged] at hl
      exact ⟨(Nat.sub_le _ 1).trans ih.1,hl.trans (Nat.le_add_left _ _)⟩
    · rw [dite_eq_right h]
      exact ih

def capacity := f.d + 1 + Probe.space f.v.n (f.s.length + f.v.n ^ 2)

theorem word_size (k : ℕ) : (advance^[k] f).word.length ≤ f.capacity := by
  rw [word,List.length_append,Codec.nat_length,capacity]
  refine Nat.add_le_add (Nat.add_le_add_right (f.budget k).1 _) ?_
  have bound := Probe.list_size ((advance^[k] f).s.map (advance^[k] f).v.act)
    (b := f.s.length + f.v.n ^ 2) (by rw [List.length_map]; exact (f.budget k).2)
  exact bound.trans (le_of_eq (congrArg (fun n => Probe.space n (f.s.length + f.v.n ^ 2))
    (f.unchanged k)))

end GI.RAM.First.Affine.Chart.Locate.Frame
