module

public import GIReduce.LogSquared.Positions.BlockMotionFactor
public import GIReduce.LogSquared.Positions.BlockPreimage

@[expose] public section

/-!
# Factor and center transport for a finite algebra with noncanonical lifts
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {σ : G → A ≃+* A} {N : Subgroup G} [N.Normal]

structure Presentation (p : ℕ) [Fact p.Prime] (σ : G → A ≃+* A) (N : Subgroup G) [N.Normal] where
  n : ℕ
  D : Centers (ZMod p) (G ⧸ N) (Fin n)
  d : Fin n → ℕ
  [positive : ∀ i, NeZero (d i)]
  chart : (A ⧸ Ring.jacobson A) ≃+* ProductRing D.K d
  move : ∀ i j g, D.W.act i (QuotientGroup.mk' N g) = j →
    Matrix (Fin (d i)) (Fin (d i)) (D.K i) ≃+* Matrix (Fin (d j)) (Fin (d j)) (D.K j)
  image : ∀ i j g h x, move i j g h (project chart x i) = project chart (σ g x) j
  scalar : ∀ i j g h a, move i j g h (Matrix.scalar _ a) =
    Matrix.scalar _ (D.arrow i j (QuotientGroup.mk' N g) h a)

attribute [instance] Presentation.positive

theorem present (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) A] [Module.Finite (ZMod p) A]
    (H : Law σ N) : Nonempty (Presentation p σ N) := by
  obtain ⟨n,K,d,hK,hA,hf,hd,⟨e⟩,_⟩ := GI.FiniteAlgebra.quotient_blocks (ZMod p) A
  let L := H.reduced e.toRingEquiv
  let C := through K d L
  refine ⟨⟨n,C.install p,d,e.toRingEquiv,
    fun _ _ _ h => factor L (FieldAction.hit_iff.mp h),?_,?_⟩⟩
  · intro i j g h x
    exact (factor_apply L (FieldAction.hit_iff.mp h) (project e.toRingEquiv x)).trans
      (congrFun (reduced_apply e.toRingEquiv (σ g) x) j)
  · exact fun _ _ _ h => factor_scalar L (FieldAction.hit_iff.mp h)

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

