module

public import GIReduce.Auxiliary.Radical.Pairs

@[expose] public section

/-!
# Bases for the translation quotient and the matched residues

The two lists for the kernel of the quotient are computed by preimages
in the original coordinates. The input includes no basis for that kernel.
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

def thinRows := Fiber.rows (Coordinates.fromBasis r) (Coordinates.fromBasis b)
  ((LinearMap.fst F M M).comp L.matched.val.toLinearMap) (Computed.radicalRows b d)

theorem thin_span : rowSpan F (L.thinRows d b r) = L.thin := by
  rw [thinRows,Fiber.span,(Computed.radical b d).2]
  ext u
  exact (bar_zero (F := F) (x := u.val.1)).symm

def lowerRows := Fiber.rows (Coordinates.fromBasis (L.upper d b).2)
  (Coordinates.fromBasis b) L.U.subtype (Lists.power b d (L.index+1))

theorem lower_span : rowSpan F (L.lowerRows d b) = L.lowerSpace := by
  rw [lowerRows,Fiber.span,Lists.power_span]
  rfl

def translations := L.lowerRows d b ++ (L.thinRows d b r).map L.diff

theorem translations_span : rowSpan F (L.translations d b r) = L.Z := by
  rw [translations,Transport.rowSpan_append,lower_span,Coordinates.rowSpan_image,thin_span]
  rfl

theorem translations_length : (L.translations d b r).length ≤ n+j := by
  rw [translations,List.length_append,List.length_map,lowerRows,thinRows,Fiber.length,Fiber.length]
  simp only [Coordinates.fromBasis,List.length_map,List.length_finRange]
  exact Nat.add_le_add_right (L.upper_size d b) _

def vector : IndexedBasis F L.V :=
  Space.basis (L.upper d b).2 _ (L.translations_span d b r)

theorem vector_size : (L.vector d b r).1 ≤ n :=
  (Space.limit (L.upper d b).2 _ (L.translations_span d b r)).trans (L.upper_size d b)

def baseRows := ((List.finRange j).map r).map L.proj.toLinearMap

omit [DecidableEq F] in
theorem base_span : rowSpan F (L.baseRows r) = L.base.toSubmodule := by
  rw [baseRows,Coordinates.rowSpan_image,rowSpan_basis,Submodule.map_top]
  rfl

def coefficients : IndexedBasis F L.base :=
  explicitBasis (Computed.semisimple b d).2 _ _ (L.base_span r)

theorem coefficients_size : (L.coefficients d b r).1 ≤ n :=
  (explicitBasis_length _ _ _ (L.base_span r)).trans (Computed.semisimple_size _ _)

end Layer

end GI.Auxiliary.Radical
