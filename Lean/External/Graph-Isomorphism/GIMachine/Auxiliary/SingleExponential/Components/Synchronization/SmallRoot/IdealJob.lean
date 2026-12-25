module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Diagonal
public import GIMachine.Auxiliary.SingleExponential.Double.Job
public import Mathlib.LinearAlgebra.Matrix.StdBasis

@[expose] public section

/-!
# One two-correction job for a list of left ideals

The alphabet and the generator list stay unchanged. For k labels
over an m-dimensional algebra, the vector dimension and the larger
correction algebra dimension both equal k²m.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite IdealTest

structure IdealJob where
  p : ℕ
  [prime : Fact p.Prime]
  G : Type
  [group : Group G]
  [decG : DecidableEq G]
  X : Type
  [letters : Fintype X]
  [decX : DecidableEq X]
  D : Tables.Subset.Domain X
  π : G →* Equiv.Perm X
  inj : Function.Injective π
  l : List G
  top : listGroup l = ⊤
  C : Type
  [ring : Ring C]
  [alg : Algebra (ZMod p) C]
  m : ℕ
  positive : 0 < m
  b : Basis (Fin m) (ZMod p) C
  k : ℕ
  nonempty : 0 < k
  ρ : RightAction G (Fin k)
  x : Fin k → C
  y : Fin k → C

namespace IdealJob

attribute [instance] prime group decG letters decX ring alg

def index (k m : ℕ) : Fin k × Fin k × Fin m ≃ Fin (k*(k*m)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

section Basis

variable {p m : ℕ} [Fact p.Prime] {C : Type} [Ring C] [Algebra (ZMod p) C]
    (b : Basis (Fin m) (ZMod p) C) (k : ℕ)

def matrixBasis : Basis (Fin (k*(k*m))) (ZMod p) (Matrix (Fin k) (Fin k) C) :=
  (b.matrix (Fin k) (Fin k)).reindex (index k m)

theorem matrixBasis_apply (i j : Fin k) (r : Fin m) :
    matrixBasis b k (index k m (i,j,r)) = Matrix.single i j (b r) := by
  rw [matrixBasis,Basis.reindex_apply,Equiv.symm_apply_apply,Basis.matrix_apply]

theorem matrixBasis_repr (M : Matrix (Fin k) (Fin k) C) (i j : Fin k) (r : Fin m) :
    (matrixBasis b k).repr M (index k m (i,j,r)) = b.repr (M i j) r := by
  rw [matrixBasis,Basis.repr_reindex_apply,Equiv.symm_apply_apply]
  simp [Basis.matrix]

end Basis

variable (q : IdealJob)

abbrev v := matrixBasis q.b q.k
abbrev d := q.k * (q.k * q.m)

theorem pos : 0 < q.d := Nat.mul_pos q.nonempty (Nat.mul_pos q.nonempty q.positive)

def job : Double.Job where
  p := q.p
  F := ZMod q.p
  k := 1
  e := Basis.singleton (Fin 1) (ZMod q.p)
  G := q.G
  X := q.X
  V := Matrix (Fin q.k) (Fin q.k) q.C
  A := q.C
  B := RowOps (Fin q.k) q.C
  q := {
    letters := q.D
    action := q.π
    faithful := q.inj
    gens := q.l
    top := q.top
    P := pair q.ρ
    m := q.m
    n := q.d
    l := q.d
    a := q.b
    b := q.v
    c := q.v.map (opLinearEquiv (ZMod q.p))
    source := Matrix.diagonal q.x
    target := Matrix.diagonal q.y }
  positive := q.pos

theorem dimension : q.job.dimension = q.d := by
  rw [Double.Job.dimension_eq]
  exact Nat.mul_one _

theorem env : q.job.env = q.p := by
  have h : q.d ≤ q.d^2 := Nat.le_self_pow (by decide) _
  apply Double.Job.effective
  · rw [dimension]
    change q.m * 1 ≤ _
    rw [Nat.mul_one]
    exact le_trans (le_trans (Nat.le_mul_of_pos_left _ q.nonempty)
      (Nat.le_mul_of_pos_left _ q.nonempty)) h
  rw [dimension]
  exact (Nat.mul_one _).le.trans h

theorem degree : q.job.degree = Fintype.card q.X := rfl

theorem solutions {I J : Fin q.k → Ideal q.C}
    (hx : ∀ j, PresentsIdeal (I j) (q.x j)) (hy : ∀ j, PresentsIdeal (J j) (q.y j)) (g : q.G) :
    g ∈ q.job.q.solutions ↔ IdealTest.Matches q.ρ I J g :=
  solutions_iff (F := ZMod q.p) q.ρ hx hy g

end IdealJob

end GI.RAM.Auxiliary.SingleExponential.Components
