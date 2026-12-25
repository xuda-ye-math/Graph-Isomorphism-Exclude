module

public import GIReduce.Auxiliary.Radical.Translations

@[expose] public section

/-!
# Solving the shift equation by one linear system

The codomain of the system is the full space of maps from matched
pairs to the translation quotient. Its dimension is at most 2n².
The signed matrix diagonal is absent from the computation.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

open GI.Position.Batches GI.Auxiliary.Common

namespace Layer

variable (L : Layer F M)
variable [DecidableEq F] {p k n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F M)

variable {j : ℕ} (r : Basis (Fin j) F L.matched)

def lookup : L.Section where
  lift c := ((Coordinates.fromBasis r).solve
    (Coordinates.fromBasis (L.coefficients d b r).2) L.read.toLinearMap c).getD 0
  projects c := Coordinates.solve_getD (Coordinates.fromBasis r)
    (Coordinates.fromBasis (L.coefficients d b r).2) L.read.toLinearMap c (L.onto c)

def equations := (r.linearMap (L.vector d b r).2).reindex finProdFinEquiv

def shift := ((Coordinates.fromBasis (L.vector d b r).2).solve
  (Coordinates.fromBasis (L.equations d b r)) L.linear L.delta).getD 0

theorem correct [Finite M] [IsSemisimpleRing L.base] :
    L.linear (L.shift d b r) = L.delta :=
  Coordinates.solve_getD _ _ _ _ L.inner

theorem shift_eq [Finite M] [IsSemisimpleRing L.base] (t : L.matched) :
    L.onLeft t (L.shift d b r) - L.onRight t (L.shift d b r) = L.delta t :=
  LinearMap.congr_fun (L.correct d b r) t

variable {m l : ℕ} (x : Basis (Fin m) F L.first) (y : Basis (Fin l) F L.second)

def origin := L.shift d b (L.pairs d b x y).2

theorem origin_exact [Finite M] [IsSemisimpleRing L.base] :
    L.linear (L.origin d b x y) = L.delta := L.correct _ _ _

theorem equation_size :
    (L.vector d b (L.pairs d b x y).2).1 * (L.pairs d b x y).1 ≤ n*(n+n) :=
  Nat.mul_le_mul (L.vector_size _ _ _) (L.pairs_size _ _ _ _)

end Layer

end GI.Auxiliary.Radical
