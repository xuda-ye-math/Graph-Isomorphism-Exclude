module

public import GIReduce.LogSquared.Positions.StackData

@[expose] public section

/-!
# Replacing the semantic bases by elimination on the two computed lists
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)

variable [DecidableEq F] (t : D.subgroup s) (B J : Short A w u r)
    (q : GeneratorCoset (naming D (D.subgroup s).subtype)) (k : D.lifted.ambient)

variable (cyclic : Stack.Cyclic (productAction D M) n)

def rowService :=
  let U := spaceAt D (D.context M) x B
  let W := backSpan D (D.context M) (targetSpace D (D.context M) y t.val J) k
  Stack.withBases (productAction D M) b cyclic U W
    (explicitBasis b U (keptRows D h s B (D.context M) x b)
      (keptRows_spec D h s B (D.context M) x b).2.2)
    (explicitBasis b W (targetRows D M h s b y t J k)
      (targetRows_spec D M h s b y t J k).2)

theorem rowService_exact :
    (rowService D M h s b x y t B J k cyclic).answer =
    (stackService D M b x cyclic r B
      (backSpan D (D.context M) (targetSpace D (D.context M) y t.val J) k)).answer := by
  unfold rowService
  simp only [explicitBasis_eq]
  rfl

theorem issued_stack (W : Submodule F V)
    (hw : W ∈ (atSite D M h s x y t B J q).requests (stackService D M b x cyclic r B)) :
    ∃ k, (rowService D M h s b x y t B J k cyclic).answer =
      (stackService D M b x cyclic r B W).answer := by
  obtain ⟨k,rfl⟩ := issued D M h s x y t B J q (stackService D M b x cyclic r) W hw
  exact ⟨k,rowService_exact D M h s b x y t B J k cyclic⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

