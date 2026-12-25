module

public import GIMachine.First.Affine.Single.Join

@[expose] public section

/-!
# Offsets of successive marked layers

Every column receives the sum of all preceding widths. The widths
can count points or clusters. The same traversal also computes the
total shift of the final singleton.
-/

namespace GI.RAM.First.Affine.Single

open Formula

variable {T : Type} (d : T → ℕ) (l : List T)

def offset (j : Fin l.length) := ∑ k : Fin l.length, if k.val < j.val then d (l.get k) else 0

theorem offset_zero (x : T) : offset d (x :: l) 0 = 0 := by simp [offset]

theorem offset_succ (x : T) (j : Fin l.length) :
    offset d (x :: l) j.succ = d x + offset d l j := by
  unfold offset
  erw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,Nat.zero_lt_succ,ite_true,
    List.get_cons_zero,Nat.succ_lt_succ_iff]
  rfl

theorem total (d : T → ℕ) (l : List T) :
    (∑ j : Fin l.length, d (l.get j)) = (l.map d).sum := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l d)

variable {α : Type} {Γ : Context α} {Y : α → Type} (u : ∀ i, Y i → ℕ)
    (xs : ∀ i, List (Y i))

theorem total_num (hn : Num Γ (fun i => (xs i).length))
    (hu : Num (Γ.bindFin fun i => (xs i).length) (fun j => u j.1 ((xs j.1).get j.2))) :
    Num Γ (fun i => ((xs i).map (u i)).sum) :=
  (hn.sumFin (f := fun i k => u i ((xs i).get k)) hu).congr (fun i => total (u i) (xs i))

theorem offset_num (hn : Num Γ (fun i => (xs i).length))
    (hu : Num (Γ.bindFin fun i => (xs i).length) (fun j => u j.1 ((xs j.1).get j.2))) :
    Num (Γ.bindFin fun i => (xs i).length) (fun j => offset (u j.1) (xs j.1) j.2) := by
  let n := fun i => (xs i).length
  let m := fun j : Σ i, Fin (n i) => n j.1
  have inner : Num ((Γ.bindFin n).bindFin m)
      (fun k => u k.1.1 ((xs k.1.1).get k.2)) := by
    refine hu.pull (Δ := (Γ.bindFin n).bindFin m) (fun k => ⟨k.1.1,k.2⟩)
      (fun i => match i with | none => none | some i => some (some i)) ?_
    rintro (_|_) _ <;> rfl
  exact (hn.liftFin n).sumFin
    (f := fun j k => if k.val < j.2.val then u j.1 ((xs j.1).get k) else 0)
    ((Num.finIndex (Γ.bindFin n) m).iteLt ((Num.finIndex Γ n).liftFin m)
      inner (Num.const _ 0))

end GI.RAM.First.Affine.Single
