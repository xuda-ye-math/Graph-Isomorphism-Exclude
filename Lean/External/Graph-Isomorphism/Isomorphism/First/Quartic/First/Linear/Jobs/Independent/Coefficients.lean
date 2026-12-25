module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Inputs

@[expose] public section

/-!
# Enumerating the homogeneous system

For each rank-one generator T, read pair j and form T b_j and c_j T.
Write the coordinate differences in the row order used by kernel
elimination. This produces the full coefficient table directly on
the prime-field coordinates, with no extension-field arithmetic.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Intertwiner

open Module GI.FiniteAlgebra
open GI.RAM.Quartic GI.RAM.Formula
open GI.RAM.First.Image

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (a : Coordinates (ZMod p) V) (l : List (End (ZMod p) V × End (ZMod p) V))

theorem checked (T : End (ZMod p) V) :
    Elimination.row (checks a l) T = Coeff.vector (l ×ˢ a.endomorphisms.tests)
      (fun z => z.2 (T * z.1.1 - z.1.2 * T)) := by
  rw [Elimination.row,Elimination.values,checks,List.map_map]
  rfl

end

namespace Input

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
    {a : ∀ i, Coordinates (ZMod (p i)) (V i)}
    {l : ∀ i, List (End (ZMod (p i)) (V i) × End (ZMod (p i)) (V i))} (h : Input Γ a l)

include h

theorem apply_checks (T : ∀ i, End (ZMod (p i)) (V i))
    (ht : Word Γ (fun i => Elimination.row (a i).endomorphisms.tests (T i))) :
    Word Γ (fun i => Elimination.row (checks (a i) (l i)) (T i)) := by
  let cs := fun i => (a i).endomorphisms.tests
  let n := fun i => (l i).length
  let f := fun i (t : End (ZMod (p i)) (V i) × End (ZMod (p i)) (V i))
    (c : End (ZMod (p i)) (V i) →ₗ[ZMod (p i)] ZMod (p i)) =>
      c (T i * t.1 - t.2 * T i)
  apply (Operators.flatten l cs f h.cols ?_).congr
  · exact fun _ => (checked ..).symm
  apply Coeff.write_matrix h.size
  let pair := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  have left := h.read (fun _ => Prod.fst) h.left
  have right := h.read (fun _ => Prod.snd) h.right
  have k := h.liftFin n
  have u := Operators.Full.product (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
    (fun z => a z.1) (fun z => T z.1) (fun z => (pair z).1)
    k.prime k.probes k.vectors (ht.liftFin n) left
  have v := Operators.Full.product (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
    (fun z => a z.1) (fun z => (pair z).2) (fun z => T z.1)
    k.prime k.probes k.vectors right (ht.liftFin n)
  exact Elimination.sub_row k.prime u v

set_option maxHeartbeats 1600000 in
theorem coefficients : Word Γ (fun i =>
    Elimination.rows (checks (a i) (l i)) (a i).endomorphisms.gens) := by
  let xs := fun i => (a i).endomorphisms.gens
  let n := fun i => (xs i).length
  have hx := h.generators_word
  have each := (h.liftFin n).apply_checks (fun z => (xs z.1).get z.2)
    (Elimination.all_rows h.cols hx)
  have allRows := Elimination.map_rows (I := fun i => End (ZMod (p i)) (V i))
    (l := xs) (cs := fun i => checks (a i) (l i)) (fun _ => id) (Elimination.count hx) each
  exact allRows.congr fun _ => by rw [List.map_id]

theorem kernel_word : Word Γ (fun i =>
    Elimination.rows (a i).endomorphisms.tests (nullspace (a i) (l i))) :=
  Elimination.kernel_with (fun i => checks (a i) (l i))
    (fun i => (a i).endomorphisms.tests) (fun i => (a i).endomorphisms.gens)
    h.prime h.test_count h.cols h.coefficients h.generators_word

theorem basis_word : Word Γ (fun i =>
    Elimination.rows (a i).endomorphisms.tests (basis (a i) (l i))) :=
  Elimination.echelon (fun i => (a i).endomorphisms.tests) (fun i => nullspace (a i) (l i))
    h.prime h.cols h.kernel_word

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Intertwiner
