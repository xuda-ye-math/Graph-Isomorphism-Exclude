module

public import GIReduce.LogSquared.Positions.TreeDualJointImage

@[expose] public section

/-!
# One change from the original label maps and inherited representations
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

variable [∀ i, Finite (X i)] [∀ i, Finite (V i)] [∀ i, Finite (F i)]
    [Fact p.Prime] [∀ i, CharP (F i) p]
    (main : CFSG) (c : CoverFacts) (hr : highThreshold ≤ r)
    (hw : ∀ i, inheritedWidth (F i) (V i) ≤ r) (hz : ∀ i, (ψ i).ker ≤ center (X i))

variable [Fintype I] [Finite H] [∀ i, Finite (A.E i)]

include main c hr hw hz in
theorem actual_change (hp : Small (sectionBits r) P)
    (hj : ∀ x, q x = 1 → (∀ i, l i x = 1) → x = 1) (h : Gap A q.ker t) :
    ∃ (a : ∀ i, Graded (projected (l i) (ψ i)) p)
      (k : ∀ i, High (a i).τ.range p r)
      (s : ∀ i, Site (a i).τ.range (gradedPassive _ (a i) (k i)).range (k i).T (sectionBits r))
      (b : ∀ i, Account p r (inheritedWidth (F i) (V i)) (s i))
      (d : ∀ i, Stripped (a i).τ.rangeRestrict p (Nat.card (ψ i).ker)),
      (∀ i, Agrees (a i).τ.range.subtype (k i) (s i) (b i)) ∧
      ∀ [Fintype ↥(leaders (axisAt s (matrixImage l ψ a)))],
        Outcome s (matrixImage l ψ a) q b (actual l) d A t := by
  have z := fun i => slot_data (l i) (ψ i) main c hr (hw i) (hz i) (p := p)
  choose a k u using z
  choose s b e using fun i => (u i).2
  let d : ∀ i, Stripped (a i).τ.rangeRestrict p (Nat.card (ψ i).ker) := fun i => (u i).1.some
  exact ⟨a,k,s,b,d,e,image_change l ψ q A a k s b d main hp hj h⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

