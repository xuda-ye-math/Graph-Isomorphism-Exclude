module

public import GIReduce.LogSquared.Positions.TreeDualJointSpec

@[expose] public section

/-!
# Charge the actual old images without any surjectivity premise on the labels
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
open Function GI.LogSquared.Models
variable {I H P : Type} [Group H] [Group P] {r p t : ℕ}
    {X : I → Type} [∀ i, Group (X i)] {F V : I → Type}
    [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (F i) (V i)]
    (l : ∀ i, H →* X i) (ψ : ∀ i, X i →* (V i ≃ₗ[F i] V i))
    (q : H →* P) (A : Named H I)
    (a : ∀ i, Graded (projected (l i) (ψ i)) p)
    (k : ∀ i, High (a i).τ.range p r)
    (s : ∀ i, Site (a i).τ.range (gradedPassive _ (a i) (k i)).range (k i).T (sectionBits r))
    (b : ∀ i, Account p r (inheritedWidth (F i) (V i)) (s i))
    (d : ∀ i, Stripped (a i).τ.rangeRestrict p (Nat.card (ψ i).ker))

abbrev actual := fun i => (l i).rangeRestrict
abbrev matrixImage := fun i => (a i).τ.rangeRestrict.comp (l i).rangeRestrict

local notation "full" => actual l
local notation "image" => matrixImage l ψ a

variable [Fintype I] [Finite H] [∀ i, Finite (X i)] [∀ i, Finite (A.E i)]

theorem image_change (main : CFSG) (hp : Small (sectionBits r) P)
    (hj : ∀ x, q x = 1 → (∀ i, l i x = 1) → x = 1) (h : Gap A q.ker t)
    [Fintype ↥(leaders (axisAt s image))] :
    Outcome s image q b full d A t := by
  let _ : ∀ i, Finite (a i).τ.range := fun i =>
    Finite.of_surjective _ (a i).τ.rangeRestrict_surjective
  exact applied s q b full d A main hp
    (fun x hx he => hj x hx (fun i => congrArg Subtype.val (he i)))
    (fun i => (l i).rangeRestrict_surjective) (fun i => (a i).τ.rangeRestrict_surjective) h

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

