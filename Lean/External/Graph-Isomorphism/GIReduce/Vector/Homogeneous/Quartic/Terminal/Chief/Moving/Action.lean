module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Order

@[expose] public section

/-!
# Conjugation on the ordered active slots

Each simple quotient kernel omits exactly one coordinate. Conjugating
its short generator list determines the new coordinate, without
calculating any isomorphism from the abstract power of simple factors.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates Decompose.Effective
open GI.Height.Compute GI.Abelian.Heavy.Compute

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]

variable (j : C.ActivePerfect) (g : N.G)

omit [DecidableEq P] in
theorem active_project_conj (x : (C.upper j.val).group) :
    C.activeSeries.project j (MulAut.conjNormal g x) =
      C.activeSeries.action j g (C.activeSeries.project j x) := by
  let S := C.activeSeries
  let q := QuotientGroup.mk' (S.lower j)
  let r := q.subgroupMap (S.upper j)
  let _ := GI.ChiefStep.section_normal (B := S.lower j) (U := S.upper j)
  change S.model j (r (MulAut.conjNormal g x)) =
    S.model j (MulAut.conjNormal (q g) ((S.model j).symm (S.model j (r x))))
  rw [MulEquiv.symm_apply_apply]
  apply congrArg (S.model j)
  apply Subtype.ext
  change q (g * x.val * g⁻¹) = q g * q x.val * (q g)⁻¹
  rw [map_mul,map_mul,map_inv]

def activeNext (k : (C.activeMaps j).Index) : (C.activeMaps j).Index :=
  (C.activeIndex j).symm (Simple.factorPerm (C.activeSeries.action j g) (C.activeIndex j k))

theorem activePerm_read (k : (C.activeMaps j).Index) :
    C.activePerm g (C.activeRead ⟨j,k⟩) = C.activeRead ⟨j,C.activeNext j g k⟩ :=
  congrArg (Sigma.mk (⟨j,Finset.mem_univ _⟩ : C.activeIndices))
    ((C.activeIndex j).apply_symm_apply _).symm

theorem activeNext_test (k : (C.activeMaps j).Index) (x : (C.upper j.val).group) :
    (C.activeMaps j).p (C.activeNext j g k) (MulAut.conjNormal g x) = 1 ↔
      (C.activeMaps j).p k x = 1 := by
  erw [C.active_test,C.active_test,C.active_project_conj,activeNext,Equiv.apply_symm_apply]
  let h := Simple.moves_factorPerm (C.activeSeries.action j g) (C.activeIndex j k)
  refine ⟨fun hx => ?_,h.at_one _⟩
  have hh := h.symm.at_one _ hx
  rwa [MulEquiv.symm_apply_apply] at hh

abbrev activeRoots (k : (C.activeMaps j).Index) : List (C.upper j.val).group :=
  ((C.activeMaps j).item k).kernel (N.domain.restrict (C.upper j.val).group)
    (GI.Abelian.Heavy.Compute.full (C.upper j.val))

theorem activeRoots_eq (k : (C.activeMaps j).Index) :
    listGroup (C.activeRoots j k) = ((C.activeMaps j).p k).ker :=
  ((C.activeMaps j).item k).kernel_eq _ _ (GI.Abelian.Heavy.Compute.generated _)

theorem activeRoots_conj (k : (C.activeMaps j).Index) :
    listGroup ((C.activeRoots j k).map (MulAut.conjNormal g)) =
      ((C.activeMaps j).p (C.activeNext j g k)).ker := by
  let e : MulAut (C.upper j.val).group := MulAut.conjNormal g
  change listGroup ((C.activeRoots j k).map e.toMonoidHom) = _
  rw [listGroup_map,C.activeRoots_eq]
  ext w
  obtain ⟨x,rfl⟩ := e.surjective w
  change e.toMonoidHom x ∈ Subgroup.map e.toMonoidHom ((C.activeMaps j).p k).ker ↔ _
  erw [Subgroup.mem_map_iff_mem (show Function.Injective e.toMonoidHom from e.injective)]
  exact (C.activeNext_test j g k x).symm

end GI.Vector.Affine.Frame.Chief

