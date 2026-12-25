module

public import GIReduce.Auxiliary.Radical.Space
public import GIReduce.Auxiliary.Common.Preimage
public import GIReduce.Auxiliary.Residue.Diagonal
public import GITheory.Auxiliary.Radical.Origin

@[expose] public section

/-!
# Rows for the matched ring

Start with the product of the two supplied coefficient bases, and
test the difference against a computed power of the radical.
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

def upper : IndexedBasis F L.U :=
  explicitBasis b L.U _ (Lists.power_span b d L.index)

theorem upper_size : (L.upper d b).1 ≤ n :=
  explicitBasis_length _ _ _ (Lists.power_span b d L.index)

def includePair : (L.first × L.second) →ₗ[F] M × M :=
  L.first.val.toLinearMap.prodMap L.second.val.toLinearMap

def gap := (LinearMap.fst F M M - LinearMap.snd F M M).comp L.includePair

variable {m l : ℕ} (x : Basis (Fin m) F L.first) (y : Basis (Fin l) F L.second)

def pairRows :=
  (Fiber.rows (Coordinates.fromBasis (Diagonal.productBasis x y)) (Coordinates.fromBasis b)
    L.gap (Lists.power b d L.index)).map L.includePair

theorem pair_span : rowSpan F (L.pairRows d b x y) = L.matched.toSubmodule := by
  rw [pairRows,Coordinates.rowSpan_image,Fiber.span,Lists.power_span]
  ext r
  constructor
  · rintro ⟨⟨a,c⟩,h,rfl⟩
    exact (L.matched_iff).mpr ⟨a.property,c.property,L.before_eq.mpr h⟩
  · intro h
    obtain ⟨ha,hc,he⟩ := L.matched_iff.mp h
    exact ⟨(⟨r.1,ha⟩,⟨r.2,hc⟩),L.before_eq.mp he,rfl⟩

def pairs : IndexedBasis F L.matched :=
  explicitBasis (Diagonal.productBasis b b) _ _ (L.pair_span d b x y)

theorem pairs_size : (L.pairs d b x y).1 ≤ n+n := explicitBasis_length _ _ _ _

theorem pair_length : (L.pairRows d b x y).length = m+l := by
  rw [pairRows,List.length_map,Fiber.length]
  simp [Coordinates.fromBasis]

end Layer

end GI.Auxiliary.Radical
