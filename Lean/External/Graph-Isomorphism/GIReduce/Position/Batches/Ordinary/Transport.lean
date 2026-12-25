module

public import GIReduce.Position.Batches.Ordinary.Input

@[expose] public section

/-!
# Ordinary subspace transport on a quotient of an alternating product

The projected answer is the exact transporter of every listed subspace
simultaneously. The supplied matrices may be projective and the action
may have a kernel. The bound counts executed requests. The position
equalizer computes intersections, and the abelian factor descent
computes the solvable subgroup. Solvable linear transport remains
an explicit argument. All operations require separate bit costs.
-/

noncomputable section

namespace GI.Position.Batches.Ordinary.Letters.Input

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module Mixed Primitive BudgetTest

universe u
variable {X ι : Type} [Fintype X] [DecidableEq X] [DecidableEq ι]
  {A : Letters X ι} (R : Input A) {F : Type*} {V : Type u}
  [Field F] [AddCommGroup V] [Module F V] [DecidableEq F] [Finite F]
  (ops : Operations.{u} X F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (ρ : ProjectiveRight F A.Product V) {n r : ℕ}
  (b : Basis (Fin n) F V) (xs ys : Fin r → List V)

abbrev size (X : Type) [Fintype X] := max 1 (Fintype.card X)

omit [Finite F] in
theorem degree_bound : (R.node ρ b xs ys).degree ≤ 2^height (size X) :=
  (le_max_right _ _).trans (height_bound _).le

def liftAnswer : Option (GeneratorCoset A.Product) :=
  ((letterRule (size X)).execute ops e (height_pos _) (R.node ρ b xs ys)
    (R.degree_bound ρ b xs ys)).answer

def count : ℕ := (letterRule (size X)).requests ops e (height_pos _)
  ⟨R.node ρ b xs ys,R.degree_bound ρ b xs ys⟩

theorem lifted :
    answers (R.liftAnswer ops e ρ b xs ys) = ordinarySet ρ xs ys ∧
      Short (R.liftAnswer ops e ρ b xs ys) ∧
      R.count ops e ρ b xs ys ≤ 2^((2*alternatingConstant + 2700)*size X*height (height (size X))) := by
  obtain ⟨h₁,h₂,h₃⟩ := letter_transport ops e (R.node ρ b xs ys)
    (show 0 < size X from le_max_left 1 (Fintype.card X)) (le_max_right _ _)
  exact ⟨h₁.trans (R.node_set ρ b xs ys),h₂,h₃⟩

variable {H : Type*} [Group H] (p : A.Product →* H) (a : ProjectiveRight F H V)

def solve : Option (GeneratorCoset H) :=
  (R.liftAnswer ops e (a.comap p) b xs ys).map (GeneratorCoset.project p)

theorem solve_exact (hp : Function.Surjective p) :
    answers (R.solve ops e b xs ys p a) = ordinarySet a xs ys := by
  have h : answers (R.solve ops e b xs ys p a) =
      p '' answers (R.liftAnswer ops e (a.comap p) b xs ys) := by
    rw [solve]
    cases R.liftAnswer ops e (a.comap p) b xs ys with
    | none => exact (Set.image_empty _).symm
    | some z => exact z.project_correct _
  rw [h,(R.lifted ops e (a.comap p) b xs ys).1]
  ext g
  exact ⟨fun ⟨_,h',e'⟩ => e' ▸ h',fun h' => by
    obtain ⟨u,rfl⟩ := hp g
    exact ⟨u,h',rfl⟩⟩

theorem solve_length (z : GeneratorCoset H) (hz : R.solve ops e b xs ys p a = some z) :
    z.generators.length ≤ Fintype.card X * Fintype.card X := by
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hz
  have he := (R.lifted ops e (a.comap p) b xs ys).2.1 w hw
  have h := card_le_degree_pow A.letterAction A.faithful
  rw [← Nat.card_congr A.equiv.toEquiv,Nat.card_eq_fintype_card (α := X)] at h
  change (w.generators.map p).length ≤ _
  rw [List.length_map]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.trans h)

theorem transport (hp : Function.Surjective p) :
    let z := R.solve ops e b xs ys p a
    answers z = {g | ∀ i, a.subspaces.act (rowSpan F (xs i)) g = rowSpan F (ys i)} ∧
      (∀ w, z = some w → w.generators.length ≤ Fintype.card X * Fintype.card X) ∧
      R.count ops e (a.comap p) b xs ys ≤
        2^((2*alternatingConstant + 2700)*size X*height (height (size X))) :=
  ⟨R.solve_exact ops e b xs ys p a hp,R.solve_length ops e b xs ys p a,
    (R.lifted ops e _ b xs ys).2.2⟩

end GI.Position.Batches.Ordinary.Letters.Input
