module

public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Numbering by last occurrences

The class order is the order of the final occurrences of the classes
in the domain list. A retained position contributes to the index of a
given class exactly when that class appears again to its right.
-/

noncomputable section

namespace GI.RAM.First.Atom.General.Orbits

open Image

variable {X : Type} {n : ℕ}

def Later (f : Fin n → X) (i : Fin n) (x : X) : Prop :=
  ∃ j, i < j ∧ f j = x

theorem at_zero (f : Fin (n+1) → X) (x : X) :
    Later f 0 x ↔ x ∈ List.ofFn (fun i : Fin n => f i.succ) := by
  rw [Later,Fin.exists_fin_succ,List.mem_ofFn]
  simp

theorem at_succ (f : Fin (n+1) → X) (i : Fin n) (x : X) :
    Later f i.succ x ↔ Later (fun j : Fin n => f j.succ) i x := by
  rw [Later,Fin.exists_fin_succ]
  simp [Later]

variable [DecidableEq X]

theorem count (f : Fin n → X) :
    (∑ i, bit (¬Later f i (f i))) = (List.ofFn f).dedup.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,at_zero]
    simp only [at_succ,ih]
    by_cases h : f 0 ∈ List.ofFn (fun i : Fin n => f i.succ)
    · rw [List.dedup_cons_of_mem h,bit_false (not_not.mpr h),Nat.zero_add]
    rw [List.dedup_cons_of_notMem h,bit_true h,List.length_cons,Nat.add_comm]

theorem rank (f : Fin n → X) (x : X) (hx : x ∈ List.ofFn f) :
    (∑ i, bit (¬Later f i (f i) ∧ Later f i x)) = (List.ofFn f).dedup.idxOf x := by
  induction n with
  | zero => simp at hx
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    rw [List.ofFn_succ,List.mem_cons] at hx
    rw [Fin.sum_univ_succ,List.ofFn_succ,at_zero,at_zero]
    simp only [at_succ]
    by_cases h : f 0 ∈ List.ofFn g
    · have hx' : x ∈ List.ofFn g := hx.elim (fun e => e.symm ▸ h) id
      rw [List.dedup_cons_of_mem h,bit_false (fun v => v.1 h),Nat.zero_add,ih g hx']
    rw [List.dedup_cons_of_notMem h]
    by_cases he : f 0 = x
    · rw [List.idxOf_cons_eq _ he,← he,bit_false (fun v => h v.2),Nat.zero_add]
      refine Finset.sum_eq_zero (fun i _ => bit_false (fun v => ?_))
      obtain ⟨j,_,hj⟩ := v.2
      exact h (List.mem_ofFn.mpr ⟨j,hj⟩)
    have hx' : x ∈ List.ofFn g := hx.resolve_left (Ne.symm he)
    rw [List.idxOf_cons_ne _ he,bit_true ⟨h,hx'⟩,ih g hx',Nat.add_comm]

end GI.RAM.First.Atom.General.Orbits
