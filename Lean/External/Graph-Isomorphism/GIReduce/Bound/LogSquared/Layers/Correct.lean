module

public import GIReduce.Bound.LogSquared.Layers.Tree

@[expose] public section

/-!
# Correctness of the composed two-stage algorithm

Only visited replies must satisfy their specifications. In particular
a rejected upper request or a failed projected intersection invokes
no further late dialogue on a fictitious pair.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Faithful.Ordinary.Frame

open GI.LogSquared.Affine

open GI.Faithful.Inflated

variable {d : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)
    (fee : ℕ) (f : F.RawServices ht hd)

def rawDirectService : F.RawLateAnswers ht hd := fun q => f (.direct q)

def rawDoubleService (z : GeneratorCoset F.Fiber) :
    (F.originalFrame z).RawLateAnswers (F.original_top ht z) hd := fun q => f (.double z q)

theorem rawDirect_resolve
    (hf : ∀ r ∈ (F.rawResolve ht hd fee .upper).requests f, r.Good (f r)) :
    (F.earlyStage ht).upper.Good (F.rawSimulated ht hd fee f .upper) := by
  unfold rawSimulated Query.induced
  erw [rawResolve,Query.reindex_run]
  erw [rawResolve,Query.reindex_requests] at hf
  exact F.rawLate_good ht hd fee (F.rawDirectService ht hd f)
    (fun r hr => hf _ (List.mem_map.mpr ⟨r,hr,rfl⟩))

theorem rawDouble_resolve (w : GeneratorCoset (j.cover.group × j.cover.group))
    (y : GeneratorCoset ((F.earlyStage ht).G w × (F.earlyStage ht).G w))
    (hf : ∀ r ∈ (F.rawResolve ht hd fee (.paired w y)).requests f, r.Good (f r)) :
    ((F.earlyStage ht).secondRequest w y).Good (F.rawSimulated ht hd fee f (.paired w y)) := by
  let z := (F.earlyStage ht).pack w y
  unfold rawSimulated Query.induced
  erw [rawResolve,Query.reindex_run]
  erw [rawResolve,Query.reindex_requests] at hf
  apply F.replay_early z
  exact (F.originalFrame z).rawLate_good (F.original_top ht z) hd fee
    (F.rawDoubleService ht hd f z) (fun r hr => hf _ (List.mem_map.mpr ⟨r,hr,rfl⟩))

theorem rawResolve_good (q : (F.earlyStage ht).Job)
    (hf : ∀ r ∈ (F.rawResolve ht hd fee q).requests f, r.Good (f r)) :
    q.Good (F.rawSimulated ht hd fee f q) := by
  cases q with
  | upper => exact F.rawDirect_resolve ht hd fee f hf
  | rows w => exact hf (.rows w) (by simp [rawResolve])
  | paired w y => exact F.rawDouble_resolve ht hd fee f w y hf

theorem rawLayers_good
    (hf : ∀ q ∈ (F.rawLayers ht hd fee).requests f, q.Good (f q)) :
    j.Good ((F.rawLayers ht hd fee).run f) := by
  rw [F.rawLayers_requests] at hf
  rw [F.rawLayers_run]
  exact F.early_good ht fee _ (fun q hq => F.rawResolve_good ht hd fee f q
    (fun r hr => hf r (List.mem_flatMap.mpr ⟨q,hq,hr⟩)))

end GI.Faithful.Ordinary.Frame
end
