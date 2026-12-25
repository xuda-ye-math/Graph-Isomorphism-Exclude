module

public import GIReduce.LogSquared.Positions.BlockLayerPlan

@[expose] public section

/-! # Bound the actual stack list and its optional affine successor -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Blocks.Sections

open GI.Position GI.Position.Batches GI.FiniteAlgebra Module

open FrameTree.Levels
variable {A k G : Type} [Ring A] [Field k] [Algebra k A] [Group G]
    {M : Layer A k G} {b : ℕ}


namespace Presentation
variable (t : Presentation M b)

def stackDims := schedule t.D t.s (t.M.profile k) t.l

theorem stack_price :
    squares t.stackDims ≤ b * M.width^2 ∧ ∀ n ∈ t.stackDims, n ≤ M.room := by
  have hd : finrank k t.M.carrier ≤ M.width := by
    rw [← t.coord.finrank_eq]
    change finrank k ((M.band.map (cut M.band).mkQ).restrictScalars k) ≤ _
    rw [Submodule.restrictScalars_map]
    exact Submodule.finrank_map_le _ _
  obtain ⟨hs,hn⟩ := block_price t.D t.s t.l k t.M t.nodup t.allI t.embeds t.periods
  rw [request_dims t.D t.s _ t.l k (fun _ => rfl)] at hs hn
  exact ⟨hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)),
    fun n h => ((hn n h).trans hd).trans M.width_le⟩

def fee (M : Layer A k G) := height k (Cover.below M.band M.left)

theorem affine_price {d : ℕ} (pos : 0 < fee M) (e : d = fee M + 1) :
    d^2 ≤ 4 * M.width^2 ∧ d ≤ M.room := by
  obtain ⟨le,lt⟩ := height_le k (Cover.below M.band M.left) _ (generator M.aligned M.cyclic)
  have h : M.width < M.room := lt pos
  have hl : fee M ≤ M.width := le
  exact ⟨(Nat.pow_le_pow_left (show d ≤ 2 * M.width by omega) 2).trans_eq (by ring),by omega⟩

theorem measured {ds : List ℕ} (calls : ds = [] ∨ (0 < fee M ∧ ds = [fee M + 1])) :
    squares (t.stackDims ++ ds) ≤ (b+4) * M.width^2 ∧
      ∀ n ∈ t.stackDims ++ ds, n ≤ M.room := by
  obtain ⟨hs,hn⟩ := t.stack_price
  rcases calls with rfl | ⟨pos,rfl⟩
  · rw [List.append_nil]
    exact ⟨hs.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),hn⟩
  obtain ⟨le,lt⟩ := affine_price pos rfl
  constructor
  · rw [add_mul]
    simpa only [squares,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      using Nat.add_le_add hs le
  intro n h
  exact (List.mem_append.mp h).elim (hn n) fun e => (List.mem_singleton.mp e).trans_le lt

end Presentation

end GI.LogSquared.Positions.Mixed.Blocks.Sections
end
