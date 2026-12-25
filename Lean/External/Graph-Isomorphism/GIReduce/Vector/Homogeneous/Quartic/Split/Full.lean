module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Vector.Homogeneous.Quartic.Split.Profile

@[expose] public section

/-!
# A common stabilizer image for a synchronized enlargement

A single base block serves all rows by conjugation. Its full kernel
image is a section of the original kernel and has the block's dimension.
The enlarged preliminary table has the same charge as the split.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split
open Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)

open GI.Faithful.Ordinary.Frame.Mixed

variable (o : I)

abbrev baseFactor := ↥(S.J A.topProjection o)

instance baseFinite : Finite (A.baseFactor S o) :=
  Finite.of_surjective _ (S.kernelMap_onto A.topProjection o)

abbrev fullFactors := fun _ : I => A.baseFactor S o

variable [Fintype I]

def attachmentFull :=
  Preliminary.state (A.fullFactors S o) (fun _ => Vector.bits p (u / Fintype.card I))
    (A.topAndBlocks S).range w (t + Fintype.card I + Fintype.card I * w) (t + Fintype.card I)

theorem attachmentFull_mass : (A.attachmentFull S o).mass = A.profile.mass := by
  change Preliminary.total (fun _ : I => Vector.bits p (u / Fintype.card I)) = Vector.bits p u
  rw [Preliminary.total,Finset.sum_const,Finset.card_univ,smul_eq_mul,Vector.bits,Vector.bits,
    ← Nat.mul_assoc,A.degree_partition S o]

theorem attachmentFull_edge (models : GI.CFSG.Factors)
    (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor) {e : ℕ} (he : 0 < e) (h : A.TopBound S) :
    Edge d e A.profile (A.attachmentFull S o) := by
  exact Vector.attachment (A.fullFactors S o) models est (fun _ => S.kernel_section A.topProjection o)
    he (Fact.out : p.Prime).one_lt A.positive (A.degree_positive S o) (A.degree_partition S o).le
    (le_refl _) (A.joint_log S h)

end GI.Vector.Homogeneous.Relative
