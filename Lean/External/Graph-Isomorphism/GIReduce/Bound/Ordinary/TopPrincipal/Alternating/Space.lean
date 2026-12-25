module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Alignment
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Selected

@[expose] public section

/-!
# Stationary comparisons on the projected spaces

Lift the entire tuple using local right inverses of the projection
maps. Agreement on the original fourth tensors implies agreement
on all tuples of outputs.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.Vector.Coordinates

variable {p d b R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {A : N.Packing K b R}
    {z : Selection A} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E) (u : S.Actions) (a : (S.simpleSlots u).Label)
    (H : Subgroup N.G)

abbrev spaceAt (i : z.family.I) := ((S.simpleSlots u).pieces i).four.W (a i)

abbrev projectAt (i : z.family.I) := ((S.simpleSlots u).pieces i).four.q (a i)

abbrev fixedAt (i : z.family.I) (g : SlotOrbit.Fix (z.motion H) i) :=
  fourth E (S.fixedLift i (SlotOrbit.up z.π H i g))

theorem stationary_at (i : z.family.I) (g : SlotOrbit.Fix (z.motion H) i)
    (f : S.spaceAt u a (z.π g.val.val i) → S.spaceAt u a i)
    (hf : ∀ v, f (S.projectAt u a _ v) =
      S.projectAt u a i (fourth E (S.lift g.val.val i) v))
    {G : Type} [Group G] (T : Normalized E G (S.spaceAt u a i)) (t : G)
    (ht : ∃ c : Eˣ, ∀ v, S.projectAt u a i (S.fixedAt H i g v) =
      (c : E) • T.act t (S.projectAt u a i v)) :
    ∃ c : Eˣ, ∀ x : ∀ k, S.spaceAt u a k, f (x (z.π g.val.val i)) = (c : E) • T.act t (x i) := by
  obtain ⟨c,hc⟩ := ht
  refine ⟨c,fun x => ?_⟩
  let w := fun k => ((S.simpleSlots u).pieces k).four.lift (a k) (x k)
  have hw (k : z.family.I) : S.projectAt u a k (w k) = x k :=
    ((S.simpleSlots u).pieces k).four.lift_eq (a k) _
  have he : S.fixedAt H i g (w i) = fourth E (S.lift g.val.val i) (w (z.π g.val.val i)) :=
    S.fixedLift_four i (SlotOrbit.up z.π H i g) w
  rw [← hw,← hw i,hf,← he,hc]

end GI.Vector.Affine.Frame.Selection.Presentation
