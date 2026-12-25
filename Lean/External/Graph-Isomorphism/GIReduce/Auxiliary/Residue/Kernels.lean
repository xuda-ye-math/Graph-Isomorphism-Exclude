module

public import GIReduce.Auxiliary.Residue.Access
public import GITheory.Auxiliary.Residue.Extension

@[expose] public section

/-!
# Computing a compressed layer from two evaluations

A canonical basis in the first image is sufficient. The target
injection and all generator actions are obtained by linear solves.
A failed kernel test returns the proper transporter on this layer.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
open GI.Position.Batches GI.Auxiliary.Common GI.FiniteAlgebra.Transport
variable {G : Type*} [Group G]
variable {A : Type*} [Ring A] [Algebra F A]
variable {B : Type*} [Ring B] [Algebra F B]

namespace Kernel

variable {V : Type*} [AddCommGroup V] [Module F V] [DecidableEq F]
  (c : Coordinates F D) (a : Coordinates F V) (f : D →ₗ[F] V)

def rows := Fiber.rows c a f []

theorem span : rowSpan F (rows c a f) = f.ker := by
  rw [rows,Fiber.span]
  have he : rowSpan F ([] : List V) = ⊥ := by simp [rowSpan]
  rw [he,Submodule.comap_bot]

theorem length : (rows c a f).length = c.gens.length := Fiber.length _ _ _ _

end Kernel

namespace Rule

variable (P : Rule F G D A B)

variable [DecidableEq F] {s p k n m t : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (L : Access G s) (d : Basis (Fin k) (ZMod p) F)
variable (a : Basis (Fin n) F A) (b : Basis (Fin m) F B) (c : Basis (Fin t) F D)

def sourceRows := Kernel.rows (Coordinates.fromBasis c) (Coordinates.fromBasis a) P.left

def targetRows := Kernel.rows (Coordinates.fromBasis c) (Coordinates.fromBasis b) P.right

def image := (List.finRange t).map c |>.map P.left

omit [DecidableEq F] in
theorem image_span : rowSpan F (P.image c) = P.left.range := by
  rw [image,Coordinates.rowSpan_image,rowSpan_basis,Submodule.map_top]

def basis := explicitBasis a P.left.range (P.image c) (P.image_span c)

theorem basis_length : (P.basis a c).1 ≤ n :=
  explicitBasis_length a _ _ (P.image_span c)

def sectionOf : P.Section where
  take x := (Coordinates.solve (Coordinates.fromBasis c) (Coordinates.fromBasis a) P.left x.val).getD 0
  lift x := Coordinates.solve_getD _ _ _ _ x.property

theorem works_iff (g : G) :
    Rows.works P.action (fun _ : Fin 1 => P.sourceRows a c)
      (fun _ => P.targetRows b c) g ↔ P.aligned g := by
  simp only [Rows.works,sourceRows,targetRows,Kernel.span,aligned,forall_const]

def test [Finite F] : Test P.aligned s :=
  match L.test d c P.action (fun _ : Fin 1 => P.sourceRows a c)
      (fun _ => P.targetRows b c) with
  | .full h => .full (fun g => (P.works_iff a b c g).mp (h g))
  | .proper z => .proper (z.weaken fun g => (P.works_iff a b c g).mpr)

end Rule

end GI.Auxiliary.Residue
