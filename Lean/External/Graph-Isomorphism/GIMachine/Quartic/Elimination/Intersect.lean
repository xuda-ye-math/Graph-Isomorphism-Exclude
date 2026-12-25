module

public import GIMachine.Quartic.Elimination.Span
public import GIMachine.Quartic.Elimination.Result

@[expose] public section

/-!
# Intersection and sum of represented subspaces

The intersection is represented by the exact kernel rows of the
normal form map modulo the second list. The first row order is
preserved. Concatenating the lists represents the sum.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open GI.FiniteAlgebra.Transport

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (a : Coordinates (ZMod p) V) (xs ys : List V)

def residualTests :=
  a.tests.map (fun c => c.comp (FiniteAlgebra.reduceRows ys a.tests))

theorem residual_width : (residualTests a ys).length = a.tests.length := List.length_map _

theorem residual_table :
    rows (residualTests a ys) xs = rows a.tests (xs.map (FiniteAlgebra.reduceRows ys a.tests)) := by
  rw [rows,rows,List.map_map]
  apply congrArg Codec.nat.list.list.put
  apply List.map_congr_left
  intro v _
  rw [values,residualTests,List.map_map]
  rfl

theorem intersect_eq :
    RowSpace.intersect a xs ys = retained (residualTests a ys) xs := by
  rw [retained,tests,residualTests,List.map_map]
  rfl

end

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]

variable (a : ∀ i, Coordinates (ZMod (p i)) (V i)) (xs ys : ∀ i, List (V i))
    (hp : Num Γ p) (hc : Num Γ (fun i => (a i).tests.length))
    (hx : Word Γ (fun i => rows (a i).tests (xs i)))
    (hy : Word Γ (fun i => rows (a i).tests (ys i)))

include hp hc hx hy in
set_option maxHeartbeats 800000 in
theorem residual :
    Word Γ (fun i => rows (residualTests (a i) (ys i)) (xs i)) := by
  let n := fun i => (xs i).length
  let T := fun i => FiniteAlgebra.reduceRows (ys i) (a i).tests
  have h := reduceRows (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
    (fun z => (a z.1).tests) (fun z => ys z.1) (fun z => (xs z.1).get z.2)
    (hp.liftFin n) (hc.liftFin n) (hy.liftFin n) (all_rows hc hx)
  exact (map_rows (l := xs) (cs := fun i => (a i).tests) (fun i => ⇑(T i)) (count hx) h).congr
    fun _ => (residual_table ..).symm

include hp hc hx hy in
theorem intersect :
    Word Γ (fun i => rows (a i).tests (RowSpace.intersect (a i) (xs i) (ys i))) := by
  have h := kernel_with (fun i => residualTests (a i) (ys i)) (fun i => (a i).tests)
    xs hp (hc.congr fun _ => (residual_width ..).symm) hc (residual a xs ys hp hc hx hy) hx
  exact h.congr fun i => congrArg (rows (a i).tests) (intersect_eq ..).symm

include hx hy in
theorem span_sum :
    Word Γ (fun i => rows (a i).tests (xs i ++ ys i)) ∧
      ∀ i, rowSpan (ZMod (p i)) (xs i ++ ys i) =
        rowSpan (ZMod (p i)) (xs i) ⊔ rowSpan (ZMod (p i)) (ys i) :=
  ⟨append_rows hx hy,fun _ => rowSpan_append ..⟩

end GI.RAM.Quartic.Elimination
