module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Letters
public import GITheory.Table.Label.Decode

@[expose] public section

/-!
# A word lift between two recognized sections

All slots moved by one element lie in the same upper subgroup. Ordinary
conjugation on that subgroup induces exactly the factor isomorphism.
At a stationary slot the finite decoder yields the same permutation
as the natural model.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Tables.Label

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i j : C.activeSlots)
    (g : N.G)

def upperMove (h : C.activePerm g i = j) (t : C.upperSection i) : C.upperSection j :=
  ⟨g * t.val * g⁻¹,by
    subst j
    exact Subgroup.Normal.conj_mem _ t.property g⟩

theorem upperMove_read (h : C.activePerm g i = j) (t : C.upperSection i) :
    C.upperRead j (C.upperMove i j g h t) = C.movingAt g i j h (C.upperRead i t) := by
  subst j
  let A := C.activeSeries
  have he : A.project i.1.val (C.upperMove i (C.activePerm g i) g rfl t) =
      A.action i.1.val g (A.project i.1.val t) := by
    apply A.inner_injective
    refine (A.action_inner i.1.val (C.upperMove i (C.activePerm g i) g rfl t)).symm.trans ?_
    change A.action i.1.val (g * t.val * g⁻¹) = _
    rw [map_mul,map_mul,map_inv,A.action_inner]
    apply MulEquiv.ext
    intro a
    simp only [MulAut.mul_apply,MulAut.conj_apply,map_mul,map_inv,MulAut.apply_inv_self]
  exact (congrFun he (GI.Simple.factorPerm (A.action i.1.val g) i.2)).trans
    ((GI.Simple.moves_factorPerm (A.action i.1.val g) i.2).coordinate_eq
      (Pi.mulSingle i.2 ((A.project i.1.val t) i.2)) (A.project i.1.val t)
        (Pi.mulSingle_eq_same _ _)).symm

variable [DecidableEq P] (main : GI.CFSG.Factors) (hi : C.needsLetters i)

theorem decode_letterPerm (u : C.slotFix i) :
    Decode.decode ((by decide : 7 ≤ 9).trans (C.letterSize i main hi).1)
        (((C.letterModel i main hi).symm.trans (C.movingAut i u)).trans
          (C.letterModel i main hi)) =
      C.letterPerm i main hi u := by
  rw [← Decode.decode_conj ((by decide : 7 ≤ 9).trans (C.letterSize i main hi).1)
    (C.letterPerm i main hi u),C.letterPerm_conj]
  rfl

end GI.Vector.Affine.Frame.Chief

end
