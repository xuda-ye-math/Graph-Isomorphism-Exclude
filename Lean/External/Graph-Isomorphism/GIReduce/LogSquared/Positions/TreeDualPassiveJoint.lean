module

public import GIReduce.LogSquared.Positions.TreeDualPassiveOutput
public import GIReduce.LogSquared.Positions.TreeDualJointActual

@[expose] public section

/-!
# The new passive image embeds in the enlarged list with no width increase
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function
variable {I H P Z O : Type} [Group H] [Group P] {r p : ℕ}
    {B : O → PassiveFactor p r} (D : PassiveData P Z B)
    (C : I → PassiveFactor p r)
    {G : I → Type} [∀ i, Group (G i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (C i).G (T i) (sectionBits r)) (f : ∀ i, H →* G i)
    (q : H →* P)

def nextPassive : PassiveData (allPassive s f q).range Z (Sum.elim B C) :=
  let u := (allPassive s f q).range.subtype
  appendPassive D C ((MonoidHom.fst _ _).comp u)
    (fun i => (Pi.evalMonoidHom _ i).comp ((MonoidHom.snd _ _).comp u))
    (fun _ h₁ h₂ => Subtype.ext (Prod.ext h₁ (funext h₂)))

variable [Fintype O] [Fintype I] [∀ i, Fintype (J i)]
    [Fintype ↥(leaders (axisAt s f))]
    {w : I → ℕ} (a : ∀ i, Account p r (w i) (s i))

theorem next_width (he : ∀ i, passiveWidth (C i) = (a i).fixedWidth) :
    (∑ k, passiveWidth (Sum.elim B C k)) + (∑ j, (retained s f a j).width) ≤
      (∑ i, passiveWidth (B i)) + ∑ i, w i := by
  rw [append_width,add_assoc]
  simp_rw [he]
  exact Nat.add_le_add_left (retained_total s f a) _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

