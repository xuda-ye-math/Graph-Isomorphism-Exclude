module

public import GITheory.Vector.Homogeneous.Split.Basic
public import GITheory.Bound.Pass.LogSize

@[expose] public section

/-!
# Certificates for the two outcomes of homogeneous reduction

All subgroups and actions refer to the denoted group. A permutation cover
is not assumed to act faithfully.
-/

namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Bound.CurrentTop

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]

structure Cyclic (K : Subgroup G) (d u : ℕ) where
  D : Subgroup K
  normal : (D.map K.subtype).Normal
  cyclic : IsCyclic D
  index : Nat.clog 2 D.index ≤ 2^20 * (d + 2 + Nat.clog 2 (u+1))^4

structure Branch (ρ : LinearRight F G V) (K : Subgroup G) where
  b : ℕ
  many : 2 ≤ b
  system : System ρ K (Fin b)
  primitive : system.τ.Primitive

abbrev Decision (ρ : LinearRight F G V) (K : Subgroup G) (d u : ℕ) :=
  Cyclic K d u ⊕ Branch ρ K

end GI.Vector.Homogeneous.Split
