module

public import GIReduce.Auxiliary.Residue.First
public import GIReduce.Algebra.Finite.Quotient

@[expose] public section
set_option Elab.async false
set_option backward.proofsInPublic true

/-!
# Explicit quotient bases and images of coefficient algebras

The lists of tests and generators for a quotient have the old lengths.
Elimination shortens the generating list to a basis.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

open GI.Position.Batches

namespace Computed

variable [DecidableEq F] {n m : ℕ}

variable {X : Type*} [AddCommGroup X] [Module F X] (c : Coordinates F X)

def indexed : IndexedBasis F X :=
  let h := echelon_correct c.gens c.tests (fun x _ => c.separates x)
  ⟨_,(rowsBasis _ (h.1.trans c.spans) h.2).map Submodule.topEquiv⟩

theorem size : (indexed c).1 ≤ c.tests.length := echelon_length _ _

variable {W : Type*} [Ring W] [Algebra F W] (π : M →ₐ[F] W)
  (w : Basis (Fin n) F W) {C : Subalgebra F M} (a : Basis (Fin m) F C)

def imageRows := ((List.finRange m).map a).map (π.comp C.val).toLinearMap

omit [DecidableEq F] in
theorem image_span : rowSpan F (imageRows π a) = (C.map π).toSubmodule := by
  rw [imageRows,Coordinates.rowSpan_image,rowSpan_basis,Submodule.map_top]
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b.val,b.property,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨⟨b,hb⟩,rfl⟩

def image : IndexedBasis F (C.map π) :=
  explicitBasis w (C.map π).toSubmodule _ (image_span π a)

theorem image_size : (image π w a).1 ≤ n := explicitBasis_length _ _ _ _

variable {J : Ideal M} [J.IsTwoSided] (b : Basis (Fin m) F M)
    (ls : List M) (h : rowSpan F ls = J.restrictScalars F)

def basis : IndexedBasis F (M ⧸ J) := indexed ((Coordinates.fromBasis b).quotient ls h)

theorem limit : (basis b ls h).1 ≤ m := by
  apply (size _).trans
  rw [Coordinates.quotient_lengths _ _ h |>.2]
  simp [Coordinates.fromBasis]

variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def radicalRows := by
  let : Algebra (ZMod p) M := Algebra.compHom M (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact GI.FiniteAlgebra.Radical.radicalBasis d b

theorem radical : (radicalRows b d).length ≤ m ∧
    rowSpan F (radicalRows b d) = (Ring.jacobson M).restrictScalars F := by
  let : Algebra (ZMod p) M := Algebra.compHom M (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h' := GI.FiniteAlgebra.Radical.radicalBasis_correct d b
  exact ⟨h'.1,h'.2.2⟩

def semisimple : IndexedBasis F (M ⧸ Ring.jacobson M) :=
  basis b _ (radical b d).2

theorem semisimple_size : (semisimple b d).1 ≤ m := limit _ _ _

end Computed

end GI.Auxiliary.Residue
