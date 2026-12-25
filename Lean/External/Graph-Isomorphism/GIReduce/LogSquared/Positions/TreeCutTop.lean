module

public import GIReduce.LogSquared.Positions.TreeCutGradePresent

@[expose] public section

/-!
# Split the band inside the semisimple top of the aligned module
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections
variable {A F G : Type} [Ring A] [Field F] [Group G] [Algebra F A]
    (M : Layer A F G)

theorem regular_top (A : Type) [Ring A] [IsArtinianRing A] :
    IsSemisimpleModule A (A ⧸ Ring.jacobson A) := by
  let J := Ring.jacobson A
  let q : (A ⧸ J) →ₛₗ[Ideal.Quotient.mk J] (A ⧸ J) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a x
        obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }
  let _ : RingHomSurjective (Ideal.Quotient.mk J) := ⟨Ideal.Quotient.mk_surjective⟩
  exact (q.isSemisimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance

theorem killed_semisimple {Z : Type} [AddCommGroup Z] [Module A Z] [IsArtinianRing A]
    (hk : Ring.jacobson A • (⊤ : Submodule A Z) = ⊥) : IsSemisimpleModule A Z := by
  let _ := regular_top A
  have kill (v : Z) : Ring.jacobson A ≤ (LinearMap.toSpanSingleton A Z v).ker := by
    intro a ha
    have he : a • v ∈ Ring.jacobson A • (⊤ : Submodule A Z) :=
      Submodule.smul_mem_smul ha (Submodule.mem_top)
    rw [hk] at he
    exact he
  let maps (v : Z) := (Ring.jacobson A).liftQ (LinearMap.toSpanSingleton A Z v) (kill v)
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun v => (maps v).range) (fun v => IsSemisimpleModule.range (maps v)) ?_
  apply top_unique
  intro v _
  apply le_iSup (fun w => (maps w).range) v
  exact ⟨(Ring.jacobson A).mkQ 1,one_smul A v⟩

abbrev moduleTop := M.W ⧸ radical A M.W
def bandImage : Submodule A (moduleTop M) := M.band.map (radical A M.W).mkQ

theorem top_split [Module.Finite F A] :
    ∃ D : Submodule A (moduleTop M), IsCompl (bandImage M) D := by
  let _ := IsArtinianRing.of_finite F A
  let _ : IsSemisimpleModule A (moduleTop M) := killed_semisimple semisimple_top
  exact exists_isCompl _

end Cut

end Mixed
end GI.LogSquared.Positions
end

