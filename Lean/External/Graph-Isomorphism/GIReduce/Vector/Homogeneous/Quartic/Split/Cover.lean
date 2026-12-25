module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Relative
public import GITheory.Vector.Homogeneous.Split.Aggregate

@[expose] public section

/-!
# The full stabilizer cover at a block

Moving a vector child to a stabilizer need not make the old presentation
faithful on the joint quotient. All invisible elements stay in the cover.
A root fixing the old top is read by the same permutation on the same points.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split
open Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)


def topProjection : Types.Projection A.top.ker A.Q where
  π := A.top
  kernel := rfl
  lift := Function.surjInv A.projects
  right_inv := Function.rightInverse_surjInv A.projects

abbrev onBlocks := S.τ.comap A.denote

abbrev fix (i : I) : Subgroup N.G := (A.onBlocks S).stabilizer i

variable (i : I)

def toStabilizer : A.fix S i →* S.L i :=
  (A.denote.comp (A.fix S i).subtype).codRestrict (S.L i) fun g => g.property

theorem toStabilizer_onto : Function.Surjective (A.toStabilizer S i) := by
  rintro ⟨g, hg⟩
  obtain ⟨z, rfl⟩ := A.onto g
  exact ⟨⟨z, hg⟩, rfl⟩

abbrev jointCover : A.fix S i →* S.Local A.topProjection i :=
  (S.send A.topProjection i).comp (A.toStabilizer S i)

theorem jointCover_onto : Function.Surjective (A.jointCover S i) :=
  (S.joint A.topProjection i).rangeRestrict_surjective.comp (A.toStabilizer_onto S i)

theorem jointClass : GammaHat d (S.Local A.topProjection i) :=
  GammaHat.of_surjective _ (S.joint A.topProjection i).rangeRestrict_surjective
    (A.bounded.subgroup _)

theorem block_faithful :
    Function.Injective ((S.localLinear A.topProjection i).left.comp
      (S.read A.topProjection i).ker.subtype) := by
  have h : (S.localLinear A.topProjection i).left = S.matrix A.topProjection i := by
    apply MonoidHom.ext
    intro g
    apply LinearEquiv.ext
    intro x
    change S.matrix A.topProjection i g⁻¹⁻¹ x = S.matrix A.topProjection i g x
    rw [inv_inv]
  rw [h]
  exact S.matrix_injective _ _

abbrev blockTop := A.output.comp (A.fix S i).subtype
abbrev blockLocal := A.localPart.comp (A.fix S i).subtype

theorem block_supported :
    (A.blockTop S i).ker ⊓ (A.blockLocal S i).ker ≤ (A.jointCover S i).ker := by
  intro g hg
  have h : A.denote g.val = 1 := MonoidHom.mem_ker.mp (A.supported ⟨hg.1,hg.2⟩)
  have he : A.toStabilizer S i g = 1 := Subtype.ext h
  rw [MonoidHom.mem_ker,jointCover,MonoidHom.comp_apply,he,map_one]

theorem block_reads (g : A.fix S i) :
    A.blockTop S i g = 1 ↔ S.read A.topProjection i (A.jointCover S i g) = 1 :=
  A.reads g.val

theorem child_model [Fintype I] :
    ∃ D : Model (S.localLinear A.topProjection i) (S.J A.topProjection i),
      Function.Injective D.σ ∧ finrank (ZMod p) D.U = u / Fintype.card I := by
  obtain ⟨D, _, hD⟩ := A.model
  refine ⟨D.child S A.topProjection i, D.child_faithful S A.topProjection i, ?_⟩
  exact (D.degree_eq S i).trans (congrArg (· / Fintype.card I) hD)

include A S i in
theorem degree_partition [Fintype I] :
    Fintype.card I * (u / Fintype.card I) = u := by
  obtain ⟨D, _, hD⟩ := A.model
  rw [← hD, ← D.degree_eq S i, ← D.dimension S i]

include A S i in
theorem degree_positive [Fintype I] : 0 < u / Fintype.card I := by
  obtain ⟨D, _, hD⟩ := A.model
  rw [← hD, ← D.degree_eq S i]
  exact D.degree_pos S i

end GI.Vector.Homogeneous.Relative
