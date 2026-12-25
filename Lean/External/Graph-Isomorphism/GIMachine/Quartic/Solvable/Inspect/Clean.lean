module

public import GIMachine.Quartic.Solvable.Inspect.Compare
public import GIMachine.Quartic.Solvable.Inspect.Backward

@[expose] public section

/-!
# Ordered deletion of zeroes and duplicates

The source list keeps the last occurrence of every nonzero value. Read
from the right and prepend a row only when it is absent from the
already cleaned suffix.
-/

namespace GI.RAM.Quartic.Inspect

open Formula GI.FiniteAlgebra Elimination First.Image

def clean {V : Type} [Zero V] [DecidableEq V] (xs : List V) :=
  (xs.filter fun x => decide (x ≠ 0)).dedup

theorem clean_cons {V : Type} [Zero V] [DecidableEq V] (x : V) (xs : List V) :
    clean (x::xs) = if x ≠ 0 ∧ x ∉ clean xs then x :: clean xs else clean xs := by
  by_cases hz : x = 0
  · simp [clean,hz]
  rw [clean,List.filter_cons,decide_eq_true hz,ite_eq_left rfl,List.dedup_cons']
  by_cases hm : x ∈ clean xs
  · exact (ite_eq_left hm).trans (ite_eq_right (fun h => h.2 hm)).symm
  · exact (ite_eq_right hm).trans (ite_eq_left ⟨hz,hm⟩).symm

namespace Visible

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, DecidableEq (A i)]
    {a : ∀ i, Coordinates (ZMod (p i)) (A i)} (h : Visible Γ a)

include h

theorem insert (x : ∀ i, A i) (xs : ∀ i, List (A i))
    (hx : Word Γ (fun i => row (a i).tests (x i)))
    (hs : Word Γ (fun i => rows (a i).tests (Inspect.clean (xs i)))) :
    Word Γ (fun i => rows (a i).tests (Inspect.clean (x i :: xs i))) := by
  have nz := bit_not (equal a x (fun _ => 0) hx h.zero)
  have fresh := bit_not (member a x (fun i => Inspect.clean (xs i)) hx hs)
  have hit := bit_and nz fresh
  apply (Word.iteEq hit (Num.const _ 1) (append_rows (singleton hx) hs) hs).congr
  intro i
  rw [clean_cons]
  simp only [bit_eq,ne_eq,List.singleton_append]
  split <;> rfl

theorem clean (xs : ∀ i, List (A i)) (hx : Word Γ (fun i => rows (a i).tests (xs i))) :
    Word Γ (fun i => rows (a i).tests (Inspect.clean (xs i))) := by
  have n := count hx
  apply backward a xs (fun _ => Inspect.clean) h.prime h.width n (empty _) n
  · intro i j
    exact (List.dedup_sublist _).length_le.trans
      ((List.length_filter_le _ _).trans (by rw [List.length_drop]; exact Nat.sub_le _ _))
  intro β Δ e inc j hj prev
  have b := h.weaken inc
  have x := row_at (Γ := Δ) (p := fun z => p (e z)) (V := fun z => A (e z))
    (cs := fun z => (a (e z)).tests) (xs := fun z => xs (e z)) (i := j)
    b.width (hx.weaken inc) hj
  exact b.insert (fun z => (xs (e z)).get (j z))
    (fun z => (xs (e z)).drop ((j z).val+1)) x prev

end Visible
end GI.RAM.Quartic.Inspect
