module

public import GIMachine.Quartic.Solvable.Inspect.Visible
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Equality and duplicate checks in separating coordinates

The tests may be redundant. Vanishing of every difference is still
equivalent to equality of the two source vectors. The same test gives
a membership scan against a variable-length row list.
-/

namespace GI.RAM.Quartic.Inspect

open Formula GI.FiniteAlgebra Elimination First.Image
open First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (a : ∀ i, Coordinates (ZMod (p i)) (V i))

theorem equal (x y : ∀ i, V i)
    (hx : Word Γ (fun i => row (a i).tests (x i)))
    (hy : Word Γ (fun i => row (a i).tests (y i))) :
    Num Γ (fun i => bit (x i = y i)) := by
  let q := fun i j => ((a i).tests.get j (x i)).val = ((a i).tests.get j (y i)).val
  apply (bit_forall (q := q) (width hx) (bit_eq_num (all_values hx).num
    (all_values hy).num)).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (a i).separates
    intro c hc
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    rw [map_sub,sub_eq_zero]
    exact ZMod.val_injective (p i) (h j)
  · intro h j
    simp only [q,h]

set_option maxHeartbeats 800000 in
theorem member (x : ∀ i, V i) (xs : ∀ i, List (V i))
    (hx : Word Γ (fun i => row (a i).tests (x i)))
    (hs : Word Γ (fun i => rows (a i).tests (xs i))) :
    Num Γ (fun i => bit (x i ∈ xs i)) := by
  let n := fun i => (xs i).length
  have hit := equal (Γ := Γ.bindFin n) (fun z => a z.1) (fun z => (xs z.1).get z.2)
    (fun z => x z.1) (all_rows (width hx) hs) (hx.liftFin n)
  apply (bit_exists (q := fun i j => (xs i).get j = x i) (count hs) hit).congr
  intro i
  exact congrArg bit (propext List.mem_iff_get.symm)

end GI.RAM.Quartic.Inspect
