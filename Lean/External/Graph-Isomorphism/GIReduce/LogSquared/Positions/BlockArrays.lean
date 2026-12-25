module

public import GIReduce.LogSquared.Positions.BlockRank

@[expose] public section

/-!
# Prime dimensions of full blocks and their actual stacked requests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy
variable {F H I : Type} [Field F] [Group H]
open Module
variable (k : Type) [Field k] {D : Centers F H I} [∀ i, Algebra k (D.K i)]

structure ArrayData (D : Centers F H I) where
  c : I → ℕ
  e : I → ℕ
  pivot : ∀ i, Fin (e i)
  left : ∀ i, Submodule (D.K i) (Arrays (D.K i) (c i) (e i))
  right : ∀ i, Submodule (D.K i) (Arrays (D.K i) (c i) (e i))
  stableL : ∀ i, Invariant (left i)
  stableR : ∀ i, Invariant (right i)

namespace ArrayData
variable (a : ArrayData D)

abbrev carrier := ∀ i, Arrays (D.K i) (a.c i) (a.e i)

def profile : Shape I where
  copies := a.c
  width := a.e
  degree i := finrank k (D.K i)
  left i := finrank (D.K i) (columns (a.left i) (a.pivot i))
  right i := finrank (D.K i) (columns (a.right i) (a.pivot i))

theorem rank (i : I) (hi : Embeds (a.left i)) :
    (a.profile k).left i ≤ (a.profile k).width i :=
  column_rank (a.stableL i) (a.pivot i) hi

theorem dimension [Fintype I] [DecidableEq I] (l : List I) (hn : l.Nodup) (hl : ∀ i, i ∈ l) :
    (l.map (a.profile k).size).sum = finrank k a.carrier := by
  let _ : ∀ i, Module.Finite k (D.K i) := fun _ => Module.Finite.of_finite
  have he : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using hl)
  unfold carrier
  rw [← List.sum_toFinset _ hn,he,Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  simp [Shape.size,profile,Arrays,Module.finrank_matrix]

theorem child_dimension (i : I) :
    finrank k (Stack.Rows (D.K i) (Fin (a.c i) → D.K i) ((a.profile k).left i)) =
      (a.profile k).child i := by
  unfold Stack.Rows
  rw [← Module.finrank_mul_finrank k (D.K i),Module.finrank_linearMap,
    Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]
  change _ = a.c i * (a.profile k).left i * finrank k (D.K i)
  ring

end ArrayData

end Blocks

end Mixed
end GI.LogSquared.Positions
end

