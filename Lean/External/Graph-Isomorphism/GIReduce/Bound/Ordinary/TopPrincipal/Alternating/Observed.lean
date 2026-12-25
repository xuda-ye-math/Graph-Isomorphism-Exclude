module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Comparison
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Projection
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Space

@[expose] public section

/-!
# Formal actions at selected alternating slots

The four concrete labels are recovered from the uniform optional
labels. The extension uses the full stabilizer image, and the formal
lift is the section obtained from the numbered natural letters.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection.Presentation

open GI.Vector.Coordinates GI.Vector.Source.Atoms Equiv

variable {p d b R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {A : N.Packing K b R}
    {z : Selection A} {E : Type} [Field E] [Algebra N.powerBase.K E]
    (S : z.Presentation E) (u : S.Actions) (a : (S.simpleSlots u).Label)
    (H : Subgroup N.G) (hf : ∀ g : H, (S.simpleSlots u).labels.act a g.val = a)

variable (i : z.family.I)

abbrev letterExtension (hi : z.isAlternating i) :=
  S.extension i u (z.letterModel i hi) (z.letterSeven i hi)
    (Function.surjInv (z.localPerm i (z.letterModel i hi)
      (z.letterSeven i hi)).rangeRestrict_surjective)
    (Function.rightInverse_surjInv _)

variable (hi : (S.atoms u a H hf).C i)

def observed : Normalized E
    (formal ((S.atoms u a H hf).B i hi) ((S.atoms u a H hf).ambient i hi))
    (S.spaceAt u a i) :=
  ((S.simpleSlots u).optional i).atomicAction hi (a i) (S.letterExtension u i hi)
    (numberedSection _ _ (S.letterExtension u i hi).full)
    (numberedSection_right _ _ _)

theorem observed_factor (g : SlotOrbit.Fix (z.motion H) i) :
    ∃ c : Eˣ, ∀ v, S.projectAt u a i (S.fixedAt H i g v) =
      (c : E) • (S.observed u a H hf i hi).act ((S.atoms u a H hf).readFixed i hi g)
        (S.projectAt u a i v) :=
  ((S.simpleSlots u).optional i).atomic_factor hi (a i) (S.letterExtension u i hi)
    (numberedSection _ _ (S.letterExtension u i hi).full)
    (numberedSection_right _ _ _) ((S.atoms u a H hf).stationary i hi g)
    (S.fixedLift i (SlotOrbit.up z.π H i g))
    (S.extension_factor i u (z.letterModel i hi) (z.letterSeven i hi)
      (Function.surjInv _) (Function.rightInverse_surjInv _) _)

abbrev bigAction (j : (S.atoms u a H hf).Big) :=
  S.observed u a H hf j.val ((S.atoms u a H hf).compressed j)

theorem big_factor (j : (S.atoms u a H hf).Big) (g : SlotOrbit.Fix (z.motion H) j.val) :
    ∃ c : Eˣ, ∀ v, S.projectAt u a j.val (S.fixedAt H j.val g v) =
      (c : E) • (S.bigAction u a H hf j).act
        (toFormal _ _ ((S.atoms u a H hf).q j g)) (S.projectAt u a j.val v) :=
  S.observed_factor u a H hf j.val _ g

end GI.Vector.Affine.Frame.Selection.Presentation
