module

public import GIReduce.Auxiliary.Residue.Labels

@[expose] public section

/-!
# Ordering the primitive central labels

The prime-field splitter lists every primitive idempotent exactly once.
Keep that order to display the permutation action without any choice of
coordinates on the simple factors.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Operators.LabelOrder

open GI.FiniteAlgebra GI.Auxiliary.Residue Module

variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    [Finite A] [IsSemisimpleRing A] (b : Basis (Fin n) (ZMod p) A)

abbrev values := (Center.prime b).values

private theorem distinct {R : Type} [CommRing R] [Finite R] [IsReduced R] [DecidableEq R]
    [Algebra (ZMod p) R] (d : Coordinates (ZMod p) R) : (Solvable.labels d).Nodup := by
  have eq : (Solvable.labels d).map Subtype.val = Solvable.projections d := by
    rw [Solvable.labels,List.map_map]
    exact List.attach_map_subtype_val _
  exact List.Nodup.of_map Subtype.val (eq.symm ▸ Solvable.projections_nodup d)

theorem nodup : (values b).Nodup := by
  let c := Center.basis b
  let := c.equivFun.injective.decidableEq
  have := Center.reduced (F := ZMod p) (A := A)
  apply (distinct (Coordinates.fromBasis c)).map (f := Center.down)
  intro i j e
  exact Subtype.ext (Subtype.ext (congrArg (fun z : Label A => z.val) e))

def number : Label A ≃ Fin (values b).length :=
  (Equiv.ofBijective (values b).get
    ⟨List.nodup_iff_injective_get.mp (nodup b),fun i =>
      List.get_of_mem ((Center.prime b).full i)⟩).symm

theorem get_number (i : Label A) : (values b).get (number b i) = i :=
  (number b).symm_apply_apply i

theorem number_get (j : Fin (values b).length) : number b ((values b).get j) = j :=
  (number b).apply_symm_apply j

end GI.Auxiliary.SingleExponential.Operators.LabelOrder
