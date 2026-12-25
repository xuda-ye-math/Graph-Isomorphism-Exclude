module

public import GIReduce.LogSquared.Positions.TreeDualImageInflate
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-!
# Relabel a field without changing ranks, transporters or scalar kernels
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service Function
variable {E F V G : Type} [Field E] [Field F] [Algebra E F]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower E F V] [Group G]
    (he : Bijective (algebraMap E F)) (A : ProjectiveRight F G V)

include he in
theorem relabel_unit (c : Fˣ) :
    ∃ a : Eˣ, ∀ x : V, (c : F) • x = (a : E) • x := by
  obtain ⟨a,ha⟩ := he.surjective c
  have hn : a ≠ 0 := fun h => c.ne_zero (ha.symm.trans (h ▸ map_zero _))
  refine ⟨Units.mk0 a hn,fun x => ?_⟩
  rw [← ha,algebraMap_smul]
  rfl

include he in
def relabel : ProjectiveRight E G V where
  act g := (A.act g).restrictScalars E
  act_mul g h := by
    obtain ⟨c,hc⟩ := A.act_mul g h
    obtain ⟨a,ha⟩ := relabel_unit (V := V) he c
    exact ⟨a,fun v => (hc v).trans (ha _)⟩

include he in
theorem relabel_rank (U : Submodule F V) :
    finrank E (U.restrictScalars E) = finrank F U := by
  have h := finrank_mul_finrank E F U
  rw [finrank_of_bijective_algebraMap he,one_mul] at h
  exact h.symm

include he in
theorem relabel_set (U W : Submodule F V) :
    spaceSet (relabel he A) (U.restrictScalars E) (W.restrictScalars E) = spaceSet A U W := by
  ext g
  change (A.subspaces.act U g).restrictScalars E = W.restrictScalars E ↔
    A.subspaces.act U g = W
  exact (Submodule.restrictScalars_injective E F V).eq_iff

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

