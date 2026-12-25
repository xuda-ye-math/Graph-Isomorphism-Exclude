module

public import GIReduce.LogSquared.Positions.BlockMotionEncode

@[expose] public section

/-!
# Isolation commutes with every transport, including changes of factor
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

namespace ArrayChart
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) {i j : Fin P.n} {g : G}
    (h : P.D.W.act i (QuotientGroup.mk' N g) = j) (X : Submodule A Z)

include h

theorem put_cross (x : R.Block i) :
    R.put j (R.cross i j g x) = U.act g (R.put i x) := by
  apply R.coord.injective
  funext l
  rw [put,LinearEquiv.apply_symm_apply]
  by_cases e : l = j
  · subst l
    rw [Pi.single_eq_same]
    rfl
  let m := P.D.W.act l (QuotientGroup.mk' N g)⁻¹
  have em : P.D.W.act m (QuotientGroup.mk' N g) = l := P.D.W.inv_act l _
  have ne : m ≠ i := fun q => e (em.symm.trans (by rw [q,h]))
  rw [Pi.single_eq_of_ne e,← R.cross_read em,put,LinearEquiv.apply_symm_apply,
    Pi.single_eq_of_ne ne]
  rw [cross,put,Pi.single_zero,map_zero,map_zero,map_zero]
  rfl

theorem chunk_move :
    (R.chunk j (U.move X g) : Set (R.Block j)) =
      R.cross i j g '' (R.chunk i X : Set (R.Block i)) := by
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨_,hz,rfl⟩,R.cross_read h z⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨_,hz,rfl⟩,(R.cross_read h z).symm⟩

theorem part_move : R.part j (U.move X g) = U.move (R.part i X) g := by
  apply SetLike.coe_injective
  change R.put j '' (R.chunk j (U.move X g) : Set (R.Block j)) =
    U.act g '' (R.put i '' (R.chunk i X : Set (R.Block i)))
  rw [R.chunk_move h,Set.image_image,Set.image_image]
  exact congrArg (fun f => f '' (R.chunk i X : Set (R.Block i))) (funext (R.put_cross h))

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

