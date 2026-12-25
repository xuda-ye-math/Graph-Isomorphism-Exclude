module

public import GIReduce.LogSquared.Positions.TreePassiveVariants

@[expose] public section

/-!
# Every filtered request is cyclic on a subgroup of the row image
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Positions.Mixed.Blocks Blocks.Sections
variable {k G : Type} [Field k] [Group G]

variable [Finite k] {L : Type} [Ring L] [Algebra k L]
    {p : Layer L k G} {b : ℕ} (t : Presentation p b)

def inGrade (j : t.Job) : Cyclic k G (t.dim j) (t.Answer j) :=
  match j with
  | .inl z => stacked k (t.sites z).problem
      (upstairs t.D z.val.1 t.π).subtype (upstairs t.D z.val.1 t.π).subtype_injective
      (lockSeeds t z.val.1)
  | .inr z =>
    letI := differences_finite k (Cover.below p.band p.left) (p.band.mkQ p.point)
      (generator p.aligned p.cyclic)
    differenceJob k z.2 (Tail.group z.1).subtype (Tail.group z.1).subtype_injective
      (tailSeeds t z.1)

variable {Z : Type} [AddCommGroup Z] [Module L Z] [Module k Z] [IsScalarTower k L Z]
    [FiniteDimensional k Z] {U : Sections.Cover L k G Z} {x y : Z}
    (D : U.Factory x y b)

def inRow (j : D.Job) : Cyclic k G (D.dim j) (D.Answer j) :=
  (inGrade (D.present j.1) j.2).along
    (Tail.group j.1.coset).subtype (Tail.group j.1.coset).subtype_injective

end Passive

end Mixed
end GI.LogSquared.Positions
end
