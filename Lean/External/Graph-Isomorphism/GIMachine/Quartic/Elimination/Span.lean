module

public import GIMachine.Quartic.Elimination.Reduce
public import GIReduce.Algebra.Finite.RowSpace

@[expose] public section

/-!
# Membership, containment and equality of row spaces

A single argument belongs to a row span when every coordinate of its
normal form vanishes. Applying this test to each row decides inclusion
and checking both inclusions decides equality of the represented spaces.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open First.Image GI.FiniteAlgebra.Transport

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]

variable (a : ∀ i, Coordinates (ZMod (p i)) (V i)) (xs ys : ∀ i, List (V i))
    (hp : Num Γ p) (hc : Num Γ (fun i => (a i).tests.length))
    (hx : Word Γ (fun i => rows (a i).tests (xs i)))
    (hy : Word Γ (fun i => rows (a i).tests (ys i)))

theorem vanishes (v : ∀ i, V i) (hv : Word Γ (fun i => row (a i).tests (v i))) :
    Num Γ (fun i => bit (v i = 0)) := by
  have ht := bit_not (bit_isZero (all_values hv).num)
  apply (noneFin (width hv) (p := fun i j => ¬ ((a i).tests.get j (v i)).val = 0) ht).congr
  intro i
  apply congrArg bit
  apply propext
  simp only [not_not,ZMod.val_eq_zero]
  constructor
  · intro h
    apply (a i).separates
    intro c hc
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact h j
  · intro h j
    rw [h,map_zero]

theorem member (v : ∀ i, V i) (hp : Num Γ p)
    (hx : Word Γ (fun i => rows (a i).tests (xs i)))
    (hv : Word Γ (fun i => row (a i).tests (v i))) :
    Num Γ (fun i => bit (v i ∈ rowSpan (ZMod (p i)) (xs i))) := by
  have h := reduceRows (fun i => (a i).tests) xs v hp (width hv) hx hv
  exact (vanishes a _ h).congr fun i =>
    congrArg bit (propext (reduceRows_iff (a i) (xs i) (v i)))

include hp hc hx hy in
set_option maxHeartbeats 800000 in
theorem included :
    Num Γ (fun i => bit (rowSpan (ZMod (p i)) (xs i) ≤ rowSpan (ZMod (p i)) (ys i))) := by
  let n := fun i => (xs i).length
  let q := fun i j => (xs i).get j ∈ rowSpan (ZMod (p i)) (ys i)
  have check := member (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
    (fun z => a z.1) (fun z => ys z.1) (fun z => (xs z.1).get z.2)
    (hp.liftFin n) (hy.liftFin n) (all_rows hc hx)
  apply (noneFin (count hx) (p := fun i j => ¬ q i j) (bit_not check)).congr
  intro i
  apply congrArg bit
  apply propext
  simp only [not_not]
  constructor
  · intro h
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (show x ∈ xs i from hx)
    exact h j
  · exact fun h j => h (row_mem (List.get_mem _ _))

include hp hc hx hy in
theorem equal_spans :
    Num Γ (fun i => bit (rowSpan (ZMod (p i)) (xs i) = rowSpan (ZMod (p i)) (ys i))) := by
  apply (bit_and (included a xs ys hp hc hx hy) (included a ys xs hp hc hy hx)).congr
  intro i
  rw [← le_antisymm_iff]

include hp hc hx hy in
theorem equality :
    Num Γ (fun i => bit (RowSpace.ofRows (ZMod (p i)) (xs i) =
      RowSpace.ofRows (ZMod (p i)) (ys i))) :=
  (equal_spans a xs ys hp hc hx hy).congr fun _ =>
    congrArg bit (propext (RowSpace.ofRows_eq _ _).symm)

include hp hc hx hy in
theorem contained [∀ i, DecidableEq (V i)] :
    Num Γ (fun i => bit (RowSpace.contained (a i) (xs i) (ys i) = true)) :=
  (included a xs ys hp hc hx hy).congr fun _ =>
    congrArg bit (propext (RowSpace.contained_correct _ _ _).symm)

end GI.RAM.Quartic.Elimination
