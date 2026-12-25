module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Lift

@[expose] public section

/-!
# A kernel test using only the displayed algebra

The projective image sees a stabilizer element through conjugation
on the full slot matrix algebra. The faithful algebra embedding
turns trivial conjugation into commutation with every prime row.
This test needs no basis in the abstract tensor factor.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates Decompose.Effective
open GI.Height.Compute GI.Abelian.Heavy.Compute

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]

variable [Nontrivial N.V] (a : C.activeSlots) (g : SlotOrbit.Fix C.activePerm a)

theorem activeKernel :
    g ∈ (ProjectiveImage.image (C.activeMotion a)).ker ↔
      ∀ A ∈ C.activeAlgebra a, N.action.act g.val * A = A * N.action.act g.val := by
  erw [ProjectiveImage.image,ChiefSection.in_kernel]
  constructor
  · intro h A hA
    obtain ⟨_,⟨B,rfl⟩,rfl⟩ := (C.activeAlgebra_iff a A).mp (row_mem hA)
    apply (N.action.conjugate_fixed g.val _).mp
    have he := C.activeMotion_realizes a g B
    erw [h] at he
    exact LinearMap.ext fun x => LinearMap.congr_fun he.symm x
  intro h B
  have fixed : ∀ A ∈ rowSpan (ZMod p) (C.activeAlgebra a), N.action.onEnd.act g.val A = A := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem x hx => exact (N.action.conjugate_fixed g.val x).mpr (h x hx)
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | smul c x _ hx => rw [map_smul,hx]
  apply C.refinement.injective (.inl a)
  erw [C.activeMotion_realizes]
  have he := fixed _ ((C.activeAlgebra_iff a _).mpr ⟨_,⟨B,rfl⟩,rfl⟩)
  exact LinearMap.ext fun x => LinearMap.congr_fun he x

theorem activeKernel_at :
    g ∈ (ProjectiveImage.image (C.activeMotion a)).ker ↔
      ∀ j : Fin (C.activeAlgebra a).length, N.action.act g.val * (C.activeAlgebra a).get j =
        (C.activeAlgebra a).get j * N.action.act g.val := by
  erw [C.activeKernel]
  refine ⟨fun h j => h _ (List.get_mem _ j),fun h A hA => ?_⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hA
  exact h j

end GI.Vector.Affine.Frame.Chief

