module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Rows
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Cells
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Membership
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Build

@[expose] public section

/-!
# Validation of the lifted rectangular grid

Clipping bounds the list used in each membership test even on invalid
traces. The subgroup test and the rectangle test are both performed
before the table is submitted. A valid grid always passes both tests.
-/

namespace GI.Vector.Homogeneous.Terminal.Principal

open GI.FiniteAlgebra GI.Faithful GI.Tables

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N M : Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    (l : Descent.Denominator N μ) (i : Subframe N μ M) (C : M.Restriction) (A : C.Grid)

def inspect (z : M.Raw) : Bool :=
  match z with
  | none => true
  | some b => i.permits l.gens b.generators

theorem inspect_iff (z : M.Raw) :
    inspect l i z = true ↔
      ∀ b : GeneratorCoset M.G, z = some b → (μ.comp i.into).ker ≤ listGroup b.generators := by
  cases z with
  | none => simp [inspect]
  | some b => simp only [inspect,Option.some.injEq,forall_eq',i.permits_kernel l.gens l.generated]

theorem checked_cell (a b : C.Row) (z : GeneratorCoset M.G) (hz : C.entries A a b = some z) :
    GI.FiniteAlgebra.PermutationProgram.Computes N.domain.ρ
      (Descent.program i l.gens z.generators) (inspect l i (C.entries A a b))
      (Descent.checks (Fintype.card P)) := by
  rw [hz]
  exact l.checked i z.generators ((C.liftCell a b (A (a,b))).short z hz)

def test :=
  Linked.validate (Relative.presentation M) C.outer (C.entries A) &&
    C.pairs.all fun ab => inspect l i (C.entries A ab.1 ab.2)

theorem test_of_good (x : M.VectorPair) (h : C.GoodGrid x.source x.target A) :
    test l i C A = true := by
  rw [test,Bool.and_eq_true,Linked.validate_iff,C.exact_entries x.source x.target A h,
    List.all_eq_true]
  refine ⟨C.vector_compatible _ _,?_⟩
  exact fun ⟨a,b⟩ _ => (inspect_iff l i _).mpr (row_stable i C _ _ A h a b)

def grid (ht : test l i C A = true) : Tables.Input M.G :=
  Linked.checked (Relative.presentation M) C.outer (C.entries A) (Bool.and_eq_true_iff.mp ht).1

variable (ht : test l i C A = true)

theorem grid_visible : Visible (μ.comp i.into) (grid l i C A ht) := by
  refine ⟨row_fixed i C,?_⟩
  intro a b
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2
  exact (inspect_iff l i _).mp (h (a,b) (C.covers a b))

theorem grid_measure (hz : M.Bounds n) :
    (grid l i C A ht).measure (Relative.presentation M) ≤ size.eval (Scales.mk d).P n := by
  have hs : M.SmallTable n (grid l i C A ht) :=
    ⟨C.bound.trans hz.dimension,fun a b => (C.liftCell a b (A (a,b))).short⟩
  rw [size,GI.Bound.Monomial.eval,pow_zero,one_mul,pow_mul,pow_mul]
  exact (hs.presentation_measure hz).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_self_pow (by decide) _) _) _)

theorem grid_exact (hs : M.action.Simple) (x : M.VectorPair)
    (h : C.GoodGrid x.source x.target A) :
    (grid l i C A ht).solutions = x.solutions := by
  change Matches C.outer (Tables.entries (C.entries A)) = _
  rw [C.exact_entries x.source x.target A h,C.vector_matches _ _ hs]
  rfl

end GI.Vector.Homogeneous.Terminal.Principal
