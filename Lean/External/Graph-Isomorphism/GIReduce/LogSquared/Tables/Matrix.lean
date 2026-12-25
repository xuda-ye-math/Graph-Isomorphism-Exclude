module

public import GIReduce.LogSquared.Tables.List

@[expose] public section

/-!
# Batch all row pairs once

Store the completed matrix in the original group. Both the trace formula
and the compression guarantee hold without any assumption on replies.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)

variable (call : Fin m → Fin m → Solver I (Answer G)) (f : Reply I)

def matrix : Solver I (Cells G m) :=
  (Collect.fill none (fun ij => call ij.1 ij.2) (GI.Tables.Layer.pairs m)).bind fun a =>
    .done fun i j => a (i,j)

omit [Group G] in
theorem matrix_apply (i j : Fin m) : (matrix call).run f i j = (call i j).run f := by
  rw [matrix,Query.run_bind,Query.run,Collect.at_index _ _ _ _ (GI.Tables.Layer.pairs_mem i j)]

omit [Group G] in
theorem matrix_requests :
    (matrix call).requests f = (GI.Tables.Layer.pairs m).flatMap fun ij => (call ij.1 ij.2).requests f := by
  rw [matrix,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]

omit [Group G] in
theorem matrix_budget (hc : ∀ i j, Budget B s 1 f (call i j)) :
    Budget B s (m^2) f (matrix call) := by
  rw [Budget,matrix_requests]
  constructor
  · refine (Query.flatMap_length_le _ _ 1 ?_).trans (by rw [GI.Tables.Layer.pairs_length,Nat.mul_one])
    exact fun ij _ => (hc ij.1 ij.2).1
  intro z hz
  obtain ⟨ij,_,hz⟩ := List.mem_flatMap.mp hz
  exact (hc ij.1 ij.2).2 _ hz

omit [Group G] in
theorem matrix_size (hc : ∀ i j, Compact s ((call i j).run f)) :
    SmallCells s ((matrix call).run f) := by
  intro i j
  rw [matrix_apply]
  exact hc i j

theorem matrix_exact (T : Table G (Fin m))
    (hc : ∀ i j, Valid f (call i j) → Exact ((call i j).run f) (T i j))
    (h : Valid f (matrix call)) : entries ((matrix call).run f) = T := by
  funext i j
  rw [entries,matrix_apply]
  apply hc
  intro z hz
  apply h
  rw [matrix_requests]
  exact List.mem_flatMap.mpr ⟨(i,j),GI.Tables.Layer.pairs_mem i j,hz⟩

theorem valid_bind {α β : Type} {x : Solver I α} {y : α → Solver I β} :
    Valid f (x.bind y) ↔ Valid f x ∧ Valid f (y (x.run f)) := by
  simp only [Valid,Query.requests_bind,List.forall_mem_append]

theorem budget_bind {α β : Type} {x : Solver I α} {y : α → Solver I β} {i j : ℕ}
    (hx : Budget B s i f x) (hy : Budget B s j f (y (x.run f))) :
    Budget B s (i+j) f (x.bind y) := by
  rw [Budget,Query.requests_bind,List.length_append,List.forall_mem_append]
  exact ⟨Nat.add_le_add hx.1 hy.1,hx.2,hy.2⟩

end GI.LogSquared.Star
