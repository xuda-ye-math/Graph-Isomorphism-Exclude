module

public import GIReduce.Auxiliary.SingleExponential.Operators.Masks
public import GITheory.Auxiliary.SingleExponential.Operators.Orientation

@[expose] public section

/-!
# The two ordered families of small tests

A right test keeps the outer block. A left test keeps the complement
of the inner block. If neither list detects a restriction, the
commutator argument fixes every factor on the source vector.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Narrow

open Recursion GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {G : Type} [Group G] {s r : ℕ} (p : Parts G s (Fin r))
    (small : ∀ i, 12 * p.n i ≤ s)

def mask (rev : Bool) (i : Fin r) :=
  if rev then (p.inner i small)ᶜ else p.outer i small

theorem balanced (rev : Bool) (i : Fin r) : p.Balanced (mask p small rev i) := by
  cases rev
  · exact p.outer_balanced i small
  exact p.balanced_compl (p.inner_balanced i small)

variable {K C V : Type*} [Field K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
    (P : Anchor (Coefficients.constant (K := K) (G := G) (C := C)) V)
variable [Finite C]

def test (rev : Bool) (i : Fin r) : Question P :=
  P.projected (linear (p.block (mask p small rev i)ᶜ)) rev

def flat {P} (Q : Question (B := Coefficients.constant (K := K) (G := G) (C := C))
    (V := V) P) (x y : V) := Q.solutions x y = Set.univ ∧ Q.D x = ⊤

variable (x y : V)

open Classical in
def seek (rev : Bool) := (List.finRange r).find? fun i =>
  decide (¬ flat (test p small P rev i) x y)

theorem found {rev : Bool} {i : Fin r} (h : seek p small P x y rev = some i) :
    ¬ flat (test p small P rev i) x y := by
  classical
  unfold seek at h
  simpa using List.find?_some h

theorem skipped {rev : Bool} (h : seek p small P x y rev = none) (i : Fin r) :
    (test p small P rev i).Free x := by
  classical
  unfold seek at h
  have e : flat (test p small P rev i) x y := by
    simpa using List.find?_eq_none.mp h i (List.mem_finRange i)
  exact Question.unrestricted _ e.1 e.2

theorem fixed [Finite G] (a : seek p small P x y false = none)
    (b : seek p small P x y true = none) (g : G) : P.ρ.act g x = x := by
  suffices P.ρ.action.stabilizer x = ⊤ from
    show g ∈ P.ρ.action.stabilizer x by rw [this]; trivial
  apply whole p
  intro i
  let X := (mask p small true i)ᶜ
  let Y := (mask p small false i)ᶜ
  have hX : X = p.inner i small := compl_compl _
  have hY : Y = (insert i (p.inner i small))ᶜ := rfl
  have hxy : Disjoint X Y := by
    rw [hX,hY]
    exact Finset.disjoint_left.mpr fun _ h u => (Finset.mem_compl.mp u) (Finset.mem_insert_of_mem h)
  have hzy : Disjoint {i} Y := by simp [hY]
  have hzx : Disjoint {i} X := by simp [hX,Parts.inner,Parts.omitted]
  have _ := (p.block_series {i}).perfect
  rw [← Subgroup.commutator_eq_self (H := p.block {i})]
  exact P.fixed_derived (linear _) (linear _) (linear _) (cross_blocks p hxy)
    (cross_blocks p hzy) (cross_blocks p hzx)
    (skipped p small P x y a i) (skipped p small P x y b i)

end GI.Auxiliary.SingleExponential.Operators.Narrow
