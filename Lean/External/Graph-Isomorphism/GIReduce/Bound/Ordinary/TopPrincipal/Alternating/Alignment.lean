module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Fixed
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.FourPieces

@[expose] public section

/-!
# Fixed lifts on fourth tensors

A slot fixed by the permutation has two presentations of its
operator. Transport the lift to the named slot before taking its
fourth tensor, or apply the fourth tensor in the moving family.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.Vector.Coordinates

variable {p d b R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {A : N.Packing K b R}
    {z : Selection A} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E) (i : z.family.I)

private theorem align_four {j : z.family.I} (h : j = i) (L : S.V j ≃ₗ[E] S.V i)
    (v : ∀ k, FourthPower.Space E (S.V k)) :
    fourth E (cast (congrArg (fun k => S.V k ≃ₗ[E] S.V i) h) L) (v i) =
      fourth E L (v j) := by
  subst j
  rfl

theorem fixedLift_four (g : z.slotStabilizer i) (v : ∀ k, FourthPower.Space E (S.V k)) :
    fourth E (S.fixedLift i g) (v i) = fourth E (S.lift g.val i) (v (z.π g.val i)) :=
  S.align_four i (z.slot_fixed i g) (S.lift g.val i) v

end GI.Vector.Affine.Frame.Selection.Presentation
