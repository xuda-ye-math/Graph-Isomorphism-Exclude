module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Goals
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Scalar

@[expose] public section

/-!
# The operator spaces at the children of a parent

We collect the tests in the common corner. Their dimensions over
the prime field agree by transitivity of the original leaves, even
when the field-fixing subgroup has several child orbits.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center} {N : Subgroup G} {k : ℕ}

private theorem bound_rank (F K V : Type) [Field F] [Field K] [Finite K] [Algebra F K]
    [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V] {n : ℕ}
    (h : finrank F V ≤ finrank F K * n) : finrank K V ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < finrank F K from finrank_pos)
  rwa [finrank_mul_finrank]

private theorem bound_product (K : Type) [Field K] {k n : ℕ}
    (V : Fin k → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, Finite (V j)] (h : ∀ j, finrank K (V j) ≤ n) :
    finrank K (K × (∀ j, V j)) ≤ 1 + k * n := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype]
  refine Nat.add_le_add_left ?_ _
  exact (Finset.sum_le_sum fun j _ => h j).trans (by simp)

namespace Fiber

variable (T : Fiber A i N k) (B : Pencils A s)

local notation "K" => Subalgebra.center F (Corner i)

def block (j : Fin k) : Submodule K (Corner i) where
  carrier := {x | eqAlg (F := F) (T.center j).symm x ∈ B.T (T.z j)}
  add_mem' := by
    intro a b ha hb
    change eqAlg (F := F) (T.center j).symm (a+b) ∈ B.T (T.z j)
    rw [map_add]
    exact (B.T _).add_mem ha hb
  zero_mem' := by
    change eqAlg (F := F) (T.center j).symm 0 ∈ B.T (T.z j)
    rw [map_zero]
    exact (B.T _).zero_mem
  smul_mem' := by
    intro r a ha
    change eqAlg (F := F) (T.center j).symm (r.val*a) ∈ B.T (T.z j)
    rw [map_mul]
    exact B.scalar _ _ ((mem_center_map_iff _ r.val).mpr r.property) _ ha

theorem block_mem (j : Fin k) (a : Corner i) :
    a ∈ T.block B j ↔ eqAlg (F := F) (T.center j).symm a ∈ B.T (T.z j) := Iff.rfl

theorem of_block (j : Fin k) (a : T.block B j) :
    Commutes A.rules (T.z j) (eqAlg (F := F) (T.center j).symm a.val) :=
  B.comm _ _ a.property

theorem prime_rank (j : Fin k) :
    finrank F (T.block B j) = finrank F (B.T (T.z j)) :=
  rank_transport (eqAlg (F := F) (T.center j).symm)
    ((T.block B j).restrictScalars F) (B.T (T.z j)) (T.block_mem B j)

theorem uniform (j : Fin k) :
    finrank F (T.block B j) = finrank F (B.T A.first) := by
  obtain ⟨g, hg⟩ := A.trans A.first (T.z j)
  rw [T.prime_rank, ← hg]
  exact rank_transport (stepEquiv A.rules _ g) _ _ (B.stable A.first g)

private theorem bound_center (F C : Type) [Field F] [Ring C] [Algebra F C]
    [IsSimpleRing C] [Finite C] (V : Submodule (Subalgebra.center F C) C) {n : ℕ}
    (h : finrank F V ≤ finrank F (Subalgebra.center F C) * n) :
    finrank (Subalgebra.center F C) V ≤ n :=
  bound_rank F (Subalgebra.center F C) V h

variable [IsSimpleRing (Corner i)]

theorem block_bound (j : Fin k) :
    finrank K (T.block B j) ≤ 2 ^ (8005 * s + 1) := by
  refine bound_center F (Corner i) (T.block B j) ?_
  rw [T.prime_rank, rank_center (eqAlg (F := F) (T.center j).symm)]
  exact B.width _

abbrev Space := K × (∀ j, T.block B j)

omit [IsSimpleRing (Corner i)] in
private theorem bound_center_prod (F C : Type) [Field F] [Ring C] [Algebra F C]
    [IsSimpleRing C] [Finite C] (V : Fin k → Submodule (Subalgebra.center F C) C) {n : ℕ}
    (h : ∀ j, finrank (Subalgebra.center F C) (V j) ≤ n) :
    finrank (Subalgebra.center F C) (Subalgebra.center F C × (∀ j, V j)) ≤ 1 + k * n :=
  bound_product (Subalgebra.center F C) (fun j => V j) h

theorem space_bound :
    finrank K (T.Space B) ≤ 1 + k * 2 ^ (8005 * s + 1) :=
  bound_center_prod F (Corner i) (T.block B) (T.block_bound B)

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
