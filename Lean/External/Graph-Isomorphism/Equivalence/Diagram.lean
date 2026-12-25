module

public import Equivalence.Split

@[expose] public section

/-!
# Lifting a permutation of a pinned Cartan matrix

The weight and coweight coordinates of Tau Ceti's simply connected datum
pair by the ordinary dot product. A permutation preserving the Cartan
matrix acts on both lattices. Induction by simple reflections proves
that the same permutation of roots works also for the coroots.
-/

noncomputable section

namespace GI.Equivalence

open TauCeti
open _root_.CFSG.Blueprint.Chevalley

namespace Pin

variable {t : DynkinType} (ht : t.Valid) (π : Equiv.Perm (Fin t.rank))
  (hp : ∀ i j, t.cartanMatrix (π i) (π j) = t.cartanMatrix i j)

local notation "P" => t.simplyConnectedRootDatum ht
local notation "b" => t.simplyConnectedBase ht

def shift : (Fin t.rank → ℤ) ≃ₗ[ℤ] (Fin t.rank → ℤ) :=
  LinearEquiv.funCongrLeft ℤ ℤ π.symm

theorem invariant (x y : Fin t.rank → ℤ) :
    (P).toLinearMap (shift π x) (shift π y) = (P).toLinearMap x y := by
  rw [DynkinType.toLinearMap_simplyConnectedRootDatum, DynkinType.toLinearMap_simplyConnectedRootDatum]
  exact π.symm.sum_comp (fun k => x k * y k)

include hp

theorem simple (i : Fin t.rank) :
    shift π ((P).root (t.simpleIndex ht i)) = (P).root (t.simpleIndex ht (π i)) ∧
    shift π ((P).coroot (t.simpleIndex ht i)) = (P).coroot (t.simpleIndex ht (π i)) := by
  rw [DynkinType.root_simpleIndex, DynkinType.root_simpleIndex,
    DynkinType.coroot_simpleIndex, DynkinType.coroot_simpleIndex]
  constructor <;> funext j <;> obtain ⟨k, rfl⟩ := π.surjective j
  · change t.cartanMatrix i (π.symm (π k)) = _
    rw [Equiv.symm_apply_apply, hp]
  · change (Pi.single i 1 : Fin t.rank → ℤ) (π.symm (π k)) = _
    simp [Pi.single_apply]

theorem propagate (i : Fin t.numRoots) :
    ∃ j, shift π ((P).root i) = (P).root j ∧ shift π ((P).coroot i) = (P).coroot j := by
  let _ := t.isReduced_simplyConnectedRootDatum ht
  refine (b).induction_simple_reflect i
    (p := fun k => ∃ j, shift π ((P).root k) = (P).root j ∧ shift π ((P).coroot k) = (P).coroot j) ?_ ?_
  · intro k hk
    obtain ⟨l, hl⟩ := (t.simpleSupportEquivSimplyConnectedBase ht).surjective ⟨k,hk⟩
    have he : t.simpleIndex ht l = k := by simpa using congrArg Subtype.val hl
    exact ⟨_, he ▸ simple ht π hp l⟩
  · rintro k l ⟨j,hj,hj'⟩ hl
    obtain ⟨m, hm⟩ := (t.simpleSupportEquivSimplyConnectedBase ht).surjective ⟨l,hl⟩
    have he : t.simpleIndex ht m = l := by simpa using congrArg Subtype.val hm
    subst l
    obtain ⟨hr,hc⟩ := simple ht π hp m
    refine ⟨(P).reflectionPerm (t.simpleIndex ht (π m)) j, ?_, ?_⟩
    · rw [← (P).reflectionPerm_root, map_sub, map_smul, ← invariant ht π, hj, hc, hr,
        (P).reflectionPerm_root]
    · rw [← (P).reflectionPerm_coroot, map_sub, map_smul, ← invariant ht π, hr, hj', hc,
        (P).reflectionPerm_coroot]

def indices : Equiv.Perm (Fin t.numRoots) :=
  Equiv.ofBijective (fun i => (propagate ht π hp i).choose)
    (Finite.injective_iff_bijective.mp fun i j h =>
      (P).root.injective ((shift π).injective
        (((propagate ht π hp i).choose_spec.1.trans (congrArg (P).root h)).trans
          (propagate ht π hp j).choose_spec.1.symm)))

theorem root_indices (i : Fin t.numRoots) : shift π ((P).root i) = (P).root (indices ht π hp i) :=
  (propagate ht π hp i).choose_spec.1

theorem coroot_indices (i : Fin t.numRoots) :
    shift π ((P).coroot i) = (P).coroot (indices ht π hp i) :=
  (propagate ht π hp i).choose_spec.2

theorem indices_simple (i : Fin t.rank) :
    indices ht π hp (t.simpleIndex ht i) = t.simpleIndex ht (π i) :=
  (P).root.injective ((root_indices ht π hp _).symm.trans (simple ht π hp i).1)

def diagram : Geck.Diagram b where
  d := {
    weightMap := (shift π).toLinearMap
    coweightMap := (shift π).symm.toLinearMap
    indexEquiv := indices ht π hp
    weight_coweight_transpose := by
      apply LinearMap.ext
      intro y
      apply LinearMap.ext
      intro x
      change (P).toLinearMap (shift π x) y = (P).toLinearMap x ((shift π).symm y)
      rw [← invariant ht π x ((shift π).symm y), LinearEquiv.apply_symm_apply]
    root_weightMap := funext (root_indices ht π hp)
    coroot_coweightMap := by
      funext i
      obtain ⟨j, rfl⟩ := (indices ht π hp).surjective i
      change (shift π).symm ((P).coroot (indices ht π hp j)) =
        (P).coroot ((indices ht π hp).symm (indices ht π hp j))
      rw [Equiv.symm_apply_apply, ← coroot_indices, LinearEquiv.symm_apply_apply]
    bijective_weightMap := (shift π).bijective
    bijective_coweightMap := (shift π).symm.bijective }
  support := by
    intro i
    let s := t.simpleSupportEquivSimplyConnectedBase ht
    have hs (j) : indices ht π hp (s j) = s (π j) := by
      simpa only [s, DynkinType.coe_simpleSupportEquivSimplyConnectedBase]
        using indices_simple ht π hp j
    change i ∈ (b).support ↔ indices ht π hp i ∈ (b).support
    constructor
    · intro hi
      obtain ⟨j, hj⟩ := s.surjective ⟨i,hi⟩
      have he : (s j).val = i := congrArg Subtype.val hj
      rw [← he, hs]
      exact (s _).property
    · intro hi
      obtain ⟨j, hj⟩ := s.surjective ⟨_,hi⟩
      obtain ⟨k,rfl⟩ := π.surjective j
      have he : (s k).val = i :=
        (indices ht π hp).injective ((hs k).trans (congrArg Subtype.val hj))
      exact he ▸ (s k).property

theorem diagram_simple (i : Fin t.rank) :
    (diagram ht π hp).base (t.simpleSupportEquivSimplyConnectedBase ht i) =
      t.simpleSupportEquivSimplyConnectedBase ht (π i) := by
  apply Subtype.ext
  simp only [Geck.Diagram.base_val, DynkinType.coe_simpleSupportEquivSimplyConnectedBase]
  exact indices_simple ht π hp i

end Pin
end GI.Equivalence
