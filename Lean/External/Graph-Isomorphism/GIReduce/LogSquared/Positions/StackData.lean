module

public import GIReduce.LogSquared.Positions.StackFaithful
public import GIReduce.LogSquared.Positions.StackRows
public import GIReduce.LogSquared.Positions.LightBases

@[expose] public section

/-!
# Concrete source and target rows for every issued subspace comparison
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

def targetRows :=
  let I := (subsets D.lifted.action).act (region J.val) t.val
  ((D.presentation h s).cyclic I (D.context M) b y).map
    ((D.context M).move k 1).symm.toLinearMap

theorem targetRows_spec :
    (targetRows D M h s b y t J k).length ≤ n ∧
    rowSpan F (targetRows D M h s b y t J k) =
      backSpan D (D.context M) (targetSpace D (D.context M) y t.val J) k := by
  have hh := (D.presentation h s).cyclic_spec
    ((subsets D.lifted.action).act (region J.val) t.val) (D.context M) b y
  unfold targetRows
  dsimp only
  rw [List.length_map,rowSpan_map,hh.2.2]
  exact ⟨hh.1,rfl⟩

variable (solver : ProductSolver D M x r)

omit [DecidableEq F] in
theorem issued (W : Submodule F V)
    (hw : W ∈ (atSite D M h s x y t B J q).requests (solver B)) :
    ∃ k, W = backSpan D (D.context M) (targetSpace D (D.context M) y t.val J) k := by
  unfold atSite byProducts at hw
  rw [Query.requests_substitute] at hw
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hw
  exact ⟨k,List.mem_singleton.mp hk⟩

theorem issued_rows (W : Submodule F V)
    (hw : W ∈ (atSite D M h s x y t B J q).requests (solver B)) :
    ∃ k, (targetRows D M h s b y t J k).length ≤ n ∧
      rowSpan F (targetRows D M h s b y t J k) = W := by
  obtain ⟨k,rfl⟩ := issued D M h s x y t B J q solver W hw
  exact ⟨k,targetRows_spec D M h s b y t J k⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

