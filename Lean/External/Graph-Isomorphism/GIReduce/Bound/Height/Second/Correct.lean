module

public import GIReduce.Bound.Height.Second.Tree

@[expose] public section

/-!
# Correctness of the composed two-stage algorithm

Only visited replies must satisfy their specifications. In particular
a rejected upper request or a failed projected intersection invokes
no further late dialogue on a fictitious pair.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Inflated

variable {d k b : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)
    (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ) (f : F.Services ht hd k)

def directService : F.LateAnswers ht hd k := fun q => f (.direct q)

def doubleService (z : GeneratorCoset F.Fiber) :
    (F.originalFrame z).LateAnswers (F.original_top ht z) hd k := fun q => f (.double z q)

theorem direct_resolve
    (hf : ∀ r ∈ (F.resolve ht hd A ha fee .upper).requests f, r.Good (f r)) :
    (F.earlyStage ht).upper.Good (F.simulated ht hd A ha fee f .upper) := by
  unfold simulated Query.induced
  erw [resolve,Query.reindex_run]
  erw [resolve,Query.reindex_requests] at hf
  exact F.late_good ht hd A ha fee (F.directService ht hd f)
    (fun r hr => hf _ (List.mem_map.mpr ⟨r,hr,rfl⟩))

theorem double_resolve (w : GeneratorCoset (j.cover.group × j.cover.group))
    (y : GeneratorCoset ((F.earlyStage ht).G w × (F.earlyStage ht).G w))
    (hf : ∀ r ∈ (F.resolve ht hd A ha fee (.paired w y)).requests f, r.Good (f r)) :
    ((F.earlyStage ht).secondRequest w y).Good (F.simulated ht hd A ha fee f (.paired w y)) := by
  let z := (F.earlyStage ht).pack w y
  unfold simulated Query.induced
  erw [resolve,Query.reindex_run]
  erw [resolve,Query.reindex_requests] at hf
  apply F.replay_early z
  exact (F.originalFrame z).late_good (F.original_top ht z) hd A ha fee
    (F.doubleService ht hd f z) (fun r hr => hf _ (List.mem_map.mpr ⟨r,hr,rfl⟩))

theorem resolve_good (q : (F.earlyStage ht).Job)
    (hf : ∀ r ∈ (F.resolve ht hd A ha fee q).requests f, r.Good (f r)) :
    q.Good (F.simulated ht hd A ha fee f q) := by
  cases q with
  | upper => exact F.direct_resolve ht hd A ha fee f hf
  | rows w => exact hf (.rows w) (by simp [resolve])
  | paired w y => exact F.double_resolve ht hd A ha fee f w y hf

theorem layers_good
    (hf : ∀ q ∈ (F.layers ht hd A ha fee).requests f, q.Good (f q)) :
    j.Good ((F.layers ht hd A ha fee).run f) := by
  rw [F.layers_requests] at hf
  rw [F.layers_run]
  exact F.early_good ht fee _ (fun q hq => F.resolve_good ht hd A ha fee f q
    (fun r hr => hf r (List.mem_flatMap.mpr ⟨q,hq,hr⟩)))

end GI.Faithful.Ordinary.Frame
