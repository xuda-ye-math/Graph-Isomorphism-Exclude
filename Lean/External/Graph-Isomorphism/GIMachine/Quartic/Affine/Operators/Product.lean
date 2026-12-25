module

public import GIMachine.Quartic.Affine.Operators.Eval
public import GIMachine.Quartic.Affine.Operators.Flat
public import GIReduce.Algebra.Finite.Scalar.Operators

@[expose] public section

/-!
# Operator products on redundant coordinates

An operator is represented by its evaluations on all the spanning
rows, flattened in the order of the operator probes. Unflattening the
right operand and evaluating the left on every result gives a product.
-/

namespace GI.RAM.Quartic.Operators

open Formula GI.FiniteAlgebra Elimination

section

variable {p : ℕ} [Fact p.Prime] {G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] (ρ : LinearRight (ZMod p) G V)
    (a : Coordinates (ZMod p) V) (T : ρ.operators)

theorem op_row : row (ρ.opTests a) T =
    Coeff.vector (a.gens ×ˢ a.tests) (fun z => z.2 (T.val z.1)) := by
  simp only [row,values,LinearRight.opTests,List.map_map]
  rfl

theorem op_matrix : rows a.tests (a.gens.map T.val) =
    Coeff.matrix a.gens a.tests (fun v c => c (T.val v)) := by
  rw [rows,List.map_map]
  rfl

end

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G V : α → Type} [∀ i, Group (G i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (ρ : ∀ i, LinearRight (ZMod (p i)) (G i) (V i))
    (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (T S : ∀ i, (ρ i).operators) (hp : Num Γ p)
    (ha : Num Γ (fun i => (a i).tests.length))
    (hx : Word Γ (fun i => rows (a i).tests (a i).gens))
    (ht : Word Γ (fun i => row ((ρ i).opTests (a i)) (T i)))
    (hs : Word Γ (fun i => row ((ρ i).opTests (a i)) (S i)))

include ha in
theorem pack (hw : Word Γ (fun i => rows (a i).tests ((a i).gens.map (T i).val))) :
    Word Γ (fun i => row ((ρ i).opTests (a i)) (T i)) := by
  have h := flatten (fun i => (a i).gens) (fun i => (a i).tests)
    (fun i v c => c ((T i).val v)) ha (hw.congr fun i => op_matrix (ρ i) (a i) (T i))
  exact h.congr fun i => (op_row (ρ i) (a i) (T i)).symm

include ha hx ht in
theorem images : Word Γ (fun i => rows (a i).tests ((a i).gens.map (T i).val)) := by
  have h := unflatten (fun i => (a i).gens) (fun i => (a i).tests)
    (fun i v c => c ((T i).val v)) (count hx) ha (ht.congr fun i => op_row (ρ i) (a i) (T i))
  exact h.congr fun i => (op_matrix (ρ i) (a i) (T i)).symm

include ha hx in
theorem identity : Word Γ (fun i => row ((ρ i).opTests (a i)) 1) := by
  apply pack ρ a (fun _ => 1) ha
  apply hx.congr
  intro i
  change _ = rows _ ((a i).gens.map id)
  rw [List.map_id]

include hp ha hx ht in
theorem apply_op (v : ∀ i, V i) (hv : Word Γ (fun i => row (a i).tests (v i))) :
    Word Γ (fun i => row (a i).tests ((T i).val (v i))) :=
  eval a (fun i => (a i).tests) (fun i => (T i).val) v hp ha ha hx
    (images ρ a T ha hx ht) hv

set_option maxHeartbeats 480000 in
include hp ha hx ht hs in
theorem product :
    Word Γ (fun i => row ((ρ i).opTests (a i)) (T i * S i)) := by
  let l := fun i => (a i).gens.map (S i).val
  let n := fun i => (l i).length
  have h := images ρ a S ha hx hs
  have w := apply_op (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (G := fun z => G z.1) (V := fun z => V z.1) (fun z => ρ z.1) (fun z => a z.1)
    (fun z => T z.1) (hp.liftFin n) (ha.liftFin n) (hx.liftFin n) (ht.liftFin n)
    (fun z => (l z.1).get z.2) (all_rows ha h)
  apply pack ρ a (fun i => T i * S i) ha
  apply (map_rows (l := l) (cs := fun i => (a i).tests) (fun i => (T i).val) (count h) w).congr
  intro i
  simp only [l,List.map_map]
  rfl

end GI.RAM.Quartic.Operators
