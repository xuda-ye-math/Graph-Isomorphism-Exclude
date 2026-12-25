module

public import GIReduce.LogSquared.Positions.TreeDualPickBudget
public import GIReduce.LogSquared.Positions.TreeDualPassiveJoint
public import GIReduce.LogSquared.Positions.TreeDualImageAgain

@[expose] public section

/-! # The passive sum and the surviving occurrences share one width budget -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup Function
open GI.Abelian.Heavy.Normalizer GI.Service
open scoped _root_.Classical
namespace Pick
variable {I H P Z O : Type} [Group H] [Group P] {r p : ℕ}
    {B : O → PassiveFactor p r} (D : PassiveData P Z B)
    (C : I → PassiveFactor p r) {G : I → Type} [∀ i, Group (G i)]
    {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, Site (G i) (C i).G (T i) (sectionBits r)) (f : ∀ i, H →* G i)
    (k : Pick (axisAt s f))
    [Fintype O] [Fintype I] [∀ i, Fintype (J i)]
    [Fintype ↥(leaders (axisAt s f))]
    {w : I → ℕ} (a : ∀ i, Account p r (w i) (s i))

theorem width (he : ∀ i, passiveWidth (C i) = (a i).fixedWidth) :
    currentWidth (k.piece s f a) (Sum.elim B C) ≤
      (∑ i, passiveWidth (B i)) + ∑ i, w i := by
  rw [currentWidth,append_width,add_assoc]
  simp_rw [he]
  exact Nat.add_le_add_left (k.total s f a) _

end Pick

end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
