module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Letters
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Model
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.JoinedScheme

@[expose] public section

/-!
# Joint coordinates for active and line slots

The fourth-power chart reads the four retained subsets of every recognized
alternating slot alongside the line indices. Its size is polynomial in the
dimension. Both parts of its action descend through the vector image.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra Module Equiv
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) [DecidableEq P] [Nontrivial N.V]
    (main : GI.CFSG.Factors)

abbrev jointScheme :=
  Join.scheme (C.simpleSlots main) C.indexedLines
    (Join.realization (π := C.activePerm) (C.refined N.powerBase.K))

abbrev jointFamily := (C.jointScheme main).family

theorem joint_count : Fintype.card (C.jointFamily main).I ≤ N.dimension ^ 132 := by
  have h := Join.count (C.simpleSlots main) C.indexedLines
    (Join.realization (π := C.activePerm) (C.refined N.powerBase.K))
  rw [finrank_baseChange,N.powerBase_dimension (N.commutant_field C.simple C.positive)] at h
  exact h.trans (Nat.pow_le_pow_left (N.action.weight_le.trans_eq N.dimension_eq.symm) _)

abbrev jointChart := (C.jointFamily main).chartOver (C.joint_count main)

theorem simple_invisible {g : N.G} (hg : g ∈ N.action.left.ker)
    (a : (C.simpleSlots main).Label) :
    (C.simpleSlots main).labels.act a g = a := by
  funext i j
  apply (C.simpleSlots main).ext i
  intro hi
  have hf : C.activePerm g i = i := DFunLike.congr_fun
    (MonoidHom.mem_ker.mp (C.invisible_perm hg)) i
  have eq := (C.simpleSlots main).move_data g i i hf hi hi (fun k => a k j)
  let u : C.slotFix i := ⟨g,(SlotOrbit.mem_fix _ _ _).mpr hf⟩
  have he := C.letterMove_stabilizer main i hi u
  rw [(C.letterPerm_eq_one i main hi _).mpr (C.movingAut_invisible i u hg),inv_one] at he
  refine eq.trans ?_
  change (Finset.map (C.letterMove main u.val i i (C.slot_fixed i u) hi hi).toEmbedding _) = _
  rw [he]
  exact Finset.map_refl

theorem joint_relative :
    N.action.left.ker ≤ (C.jointChart main).labels.toPerm.ker := by
  intro g hg
  have hgi := N.action.left.ker.inv_mem hg
  have hi : N.powerBase.representation.act g⁻¹ = LinearMap.id :=
    LinearMap.ext ((N.action.left_eq_one _).mp hgi)
  have hid : ∀ v, (FourthPower.change N.powerBase.K N.powerBase.representation).act g⁻¹ v = v := by
    intro v
    change ((N.powerBase.representation.act g⁻¹).baseChange N.powerBase.K) v = v
    rw [hi,LinearMap.baseChange_id]
    rfl
  apply Perm.ext
  intro i
  let A := C.jointFamily main
  apply A.numbering.injective
  refine (A.relabel_eq A.numbering i g⁻¹).trans ?_
  funext k
  change C.activeSlots ⊕ C.otherSlots at k
  cases k with
  | inl j =>
    exact congrFun (C.simple_invisible main hgi
      (fun k => A.numbering i (.inl k))) j
  | inr j =>
    exact Join.Quartic.invisible_line (π := C.activePerm) (C.refined N.powerBase.K)
      C.indexedLines hid j _

end GI.Vector.Affine.Frame.Chief

end
