module

public import GITheory.Position.Batches.Alignment
public import GIReduce.Algebra.Finite.UnitLift
public import GIReduce.Algebra.Finite.UnitTest

@[expose] public section

/-!
# Solving the span condition at a given ambient element

Apply the given lift to the source rows. The opposite coefficient
algebra acts on these rows on the left. A two-copy unit test followed
by a linear inverse calculation returns a coefficient unit in the
original algebra. This is also the test for the batch stabilizer.
-/

noncomputable section

namespace GI.Position.Batches.Context

open GI.FiniteAlgebra Module MulOpposite

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) {p k m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs ts : List V) (g : H)

def coeffAction (F C V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] :
    Cᵐᵒᵖ →ₐ[F] End F V := Algebra.lsmul F F V

def movedRows : List V := rs.map (D.action.act g).toLinearMap

theorem moved_map (u : Cˣ) :
    (rowSpan F (D.movedRows rs g)).map (coeffAction F C V (op u.val)) =
    (rowSpan F rs).map (D.move g u).toLinearMap := by
  rw [movedRows,rowSpan_map,← Submodule.map_comp]
  rfl

variable [DecidableEq F]

def rawCorrection : Option Cᵐᵒᵖ :=
  TwoCopies.unitTest (a.map (opLinearEquiv F)) (coeffAction F C V)
    (Coordinates.fromBasis b) (D.movedRows rs g) ts d

theorem raw_some {u : Cᵐᵒᵖ} (h : D.rawCorrection d a b rs ts g = some u) :
    IsUnit u ∧ (rowSpan F (D.movedRows rs g)).map (coeffAction F C V u) = rowSpan F ts :=
  TwoCopies.unitTest_some _ _ _ _ _ _ h

def correction : Option Cˣ :=
  (D.rawCorrection d a b rs ts g).pmap (p := IsUnit) (fun u hu => withInverse a u.unop hu.unop)
    (fun _ h => (D.raw_some d a b rs ts g h).1)

theorem correction_some {u : Cˣ} (h : D.correction d a b rs ts g = some u) :
    (rowSpan F rs).map (D.move g u).toLinearMap = rowSpan F ts := by
  obtain ⟨z,hz,he,rfl⟩ := Option.pmap_eq_some_iff.mp h
  rw [← D.moved_map]
  exact (D.raw_some d a b rs ts g he).2

theorem correction_iff :
    (D.correction d a b rs ts g).isSome ↔ D.aligns (rowSpan F rs) (rowSpan F ts) g := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h
    exact ⟨u,D.correction_some d a b rs ts g hu⟩
  · rintro ⟨u,hu⟩
    rw [correction,Option.isSome_pmap,rawCorrection,TwoCopies.unitTest_iff]
    exact ⟨Units.opEquiv.symm (op u),(D.moved_map rs g u).trans hu⟩

include a in
theorem correction_size :
    (TwoCopies.tests (coeffAction F C V) (Coordinates.fromBasis b)
      (D.movedRows rs g) ts).length = 2*(rs.length+ts.length)*n ∧
    finrank F (TwoCopies.pairAlgebra (coeffAction F C V) (D.movedRows rs g) ts) ≤ 4*m := by
  refine ⟨?_,TwoCopies.dimension (a.map (opLinearEquiv F)) _ (Coordinates.fromBasis b) _ _⟩
  simp [TwoCopies.tests_length,Coordinates.fromBasis,movedRows]

end GI.Position.Batches.Context
