module

public import GIMachine.Quartic.Solvable.Evaluate.Model
public import GIMachine.Quartic.Affine.Operators.Eval
public import GITheory.Algebra.Finite.Solvable.Conjugation
public import GIMachine.Quartic.Elimination.Size
public import GIMachine.Quartic.Elimination.Lift

@[expose] public section

/-!
# Affine tags for tracked sifting

A tag records the images of a spanning list and the displacement at
the origin. All rows are visible through the same separating tests.
No choice of an independent subset is required in the input.
-/

noncomputable section

namespace GI.RAM.Quartic.Evaluate

open Formula First First.Atom First.Image First.Labels Aligned.Common

open GI.FiniteAlgebra

structure Action where
  view : View
  p : ℕ
  [prime : Fact p.Prime]
  V : Type
  [add : AddCommGroup V]
  [space : Module (ZMod p) V]
  ρ : LinearRight (ZMod p) view.G V
  a : Coordinates (ZMod p) V
  f : view.G → V
  law : ρ.Cocycle f

attribute [instance] Action.prime Action.add Action.space

namespace Action

variable (A : Action)

def matrix (g : A.view.G) := Elimination.rows A.a.tests (A.a.gens.map (A.ρ.act g))
def value (g : A.view.G) := Elimination.row A.a.tests (A.f g)
def tag (g : A.view.G) := pair (A.matrix g) (A.value g)

def capacity := 2 * Elimination.capacity A.p A.a.gens.length A.a.tests.length + 1 +
  (A.a.tests.length + 1 + A.a.tests.length * A.p)

theorem bound (g : A.view.G) : (A.tag g).length ≤ A.capacity := by
  rw [tag,pair_length,capacity]
  have h := Elimination.rows_length A.a.tests (A.a.gens.map (A.ρ.act g))
  rw [List.length_map] at h
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
    (Coeff.vector_length A.a.tests (fun c => c (A.f g)))

def model : Model := ⟨A.view, A.tag, A.capacity, A.bound⟩

theorem matrix_one : A.matrix 1 = Elimination.rows A.a.tests A.a.gens := by
  rw [matrix,show ⇑(A.ρ.act 1) = id from funext A.ρ.act_one,List.map_id]

theorem value_one : A.value 1 = Elimination.row A.a.tests 0 := by
  rw [value,A.ρ.cocycle_one A.f A.law]

theorem inverse_offset (g : A.view.G) : A.f g⁻¹ = -A.ρ.act g⁻¹ (A.f g) := by
  have h := A.law g g⁻¹
  rw [mul_inv_cancel, A.ρ.cocycle_one A.f A.law] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

end Action

structure Known {α : Type} (Γ : Context α) (A : α → Action) : Prop where
  degree : Num Γ (fun i => (A i).view.n)
  prime : Num Γ (fun i => (A i).p)
  width : Num Γ (fun i => (A i).a.tests.length)
  basis : Word Γ (fun i => Elimination.rows (A i).a.tests (A i).a.gens)

namespace Known

variable {α β : Type} {Γ : Context α} {Δ : Context β} {A : α → Action} (k : Known Γ A)
include k

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ i b, Δ.val (r i) b = Γ.val i (e b)) :
    Known Δ (fun b => A (e b)) where
  degree := k.degree.pull e r hr
  prime := k.prime.pull e r hr
  width := k.width.pull e r hr
  basis := k.basis.pull e r hr

theorem liftFin (n : α → ℕ) : Known (Γ.bindFin n) (fun z => A z.1) :=
  k.pull Sigma.fst some (fun _ _ => rfl)

theorem count : Num Γ (fun i => (A i).a.gens.length) :=
  Elimination.count k.basis

theorem capacity : Num Γ (fun i => (A i).capacity) :=
  (((Num.const _ 2).mul (Elimination.capacity_num k.prime k.count k.width)).add
    (Num.const _ 1)).add ((k.width.add (Num.const _ 1)).add (k.width.mul k.prime))

theorem zero : Word Γ (fun i => Elimination.row (A i).a.tests 0) :=
  Elimination.zero_row (fun i => (A i).a.tests) k.width

theorem one : Word Γ (fun i => (A i).tag 1) :=
  writePair (k.basis.congr fun i => (A i).matrix_one.symm)
    (k.zero.congr fun i => (A i).value_one.symm)

end Known

end GI.RAM.Quartic.Evaluate
