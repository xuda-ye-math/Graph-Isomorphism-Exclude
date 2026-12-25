module

public import GITheory.Auxiliary.Residue.Diagonal
public import GIReduce.Algebra.Finite.UnitTest
public import GIReduce.Algebra.Finite.UnitLift

@[expose] public section

/-!
# Computing corrections in the original product algebra

The two lists have exactly the quotient dimension. The one unit test
runs on the full coefficient product and returns both inverse matrices.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Diagonal

open Module GI.FiniteAlgebra MulOpposite

variable {F W : Type*} [Field F] [Ring W] [Algebra F W]
variable {A : Type*} [Ring A] [Algebra F A]
variable {B : Type*} [Ring B] [Algebra F B]

variable (f : A →ₐ[F] W) (g : B →ₐ[F] W)

variable [DecidableEq F] {p k n m l : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (w : Basis (Fin n) F W)
  (a : Basis (Fin m) F A) (b : Basis (Fin l) F B) (z : W)

open GI.Auxiliary.Common

def rows : List (W × W) := ((List.finRange n).map w).map (line F z)

omit [DecidableEq F] in
theorem span : rowSpan F (rows w z) = (line F z).range := by
  rw [rows,Coordinates.rowSpan_image,rowSpan_basis,Submodule.map_top]

def productBasis : Basis (Fin (m+l)) F (A × B) := (a.prod b).reindex finSumFinEquiv

def search := TwoCopies.unitTest ((productBasis a b).map (opLinearEquiv F))
  (action f g) (Coordinates.fromBasis (productBasis w w)) (rows w 1) (rows w z) d

def choose : Option (A × B)ˣ :=
  (search f g d w a b z).pmap (p := IsUnit)
    (fun x h => withInverse (productBasis a b) x.unop h.unop)
    (fun _ hx => (TwoCopies.unitTest_some _ _ _ _ _ _ hx).1)

theorem chosen {u : (A × B)ˣ} (h : choose f g d w a b z = some u) :
    f (first u).val * z = g (second u).val := by
  obtain ⟨x,hx,he,rfl⟩ := Option.pmap_eq_some_iff.mp h
  apply (moves f g z _).mp
  rw [← span w,← span w]
  exact (TwoCopies.unitTest_some _ _ _ _ _ _ he).2

theorem choose_iff : (choose f g d w a b z).isSome ↔
    ∃ u : (A × B)ˣ, f (first u).val * z = g (second u).val := by
  constructor
  · intro hh
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp hh
    exact ⟨u,chosen _ _ _ _ _ _ _ hu⟩
  · rintro ⟨u,h⟩
    rw [choose,Option.isSome_pmap,search,TwoCopies.unitTest_iff,span,span]
    exact ⟨turn u,(moves f g z u).mpr h⟩

end GI.Auxiliary.Residue.Diagonal
