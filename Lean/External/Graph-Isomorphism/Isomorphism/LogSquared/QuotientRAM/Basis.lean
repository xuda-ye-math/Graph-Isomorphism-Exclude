module

public import Isomorphism.LogSquared.QuotientRAM.Interval

@[expose] public section

/-! # A true elimination basis of the prime section -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.Quartic.Elimination
open scoped Elementary IsMulCommutative

namespace Abelian
variable {c} (A : Abelian c)

abbrev rank := A.interval.coordinates.dimension
abbrev basis := A.interval.coordinates.elimBasis
abbrev chart := Coordinates.fromBasis A.basis

theorem rank_le : A.rank ≤ m^2 := by
  apply A.interval.coordinates.dimension_le_probes.trans
  rw [A.interval.sizes.2]
  exact reduced_short c A.gens

def basisRep (j : Fin A.rank) : A.group :=
  A.interval.lift (A.basis j)

theorem represents (j : Fin A.rank) :
    Additive.ofMul (A.interval.image (A.basisRep j)) = A.basis j :=
  congrArg Additive.ofMul (A.interval.lift_spec (A.basis j))

def vector (g : A.group) : A.interval.V := Additive.ofMul (A.interval.image g)

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (a : ∀ i, Abelian (z i)) (h : Visible a Γ)
include h

theorem basis_rows :
    Word Γ (fun i => rows (a i).interval.coordinates.tests
      ((List.finRange (a i).rank).map (a i).basis)) :=
  Operators.basis (p := fun i => (a i).interval.q)
    (V := fun i => (a i).interval.V) (fun i => (a i).interval.coordinates)
    h.prime h.width h.basis

theorem rank_num : Num Γ (fun i => (a i).rank) := by
  apply (Elimination.count (basis_rows a h)).congr
  intro i
  rw [List.length_map,List.length_finRange]

theorem standard (v : ∀ i, (a i).interval.V)
    (hv : Word Γ (fun i => row (a i).interval.coordinates.tests (v i))) :
    Word Γ (fun i => row (a i).chart.tests (v i)) :=
  Operators.toBasis (p := fun i => (a i).interval.q) (V := fun i => (a i).interval.V)
    (n := fun i => (a i).rank) (fun i => (a i).interval.coordinates)
    (fun i => (a i).basis) h.prime h.width (rank_num a h) (basis_rows a h) v hv

end Abelian

end GI.LogSquared.QuotientChief
end
