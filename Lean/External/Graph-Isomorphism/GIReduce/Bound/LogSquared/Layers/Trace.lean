module

public import GIReduce.Bound.LogSquared.Layers.Correct

@[expose] public section

/-!
# Shape and cost of the expanded structural trace

There is always one direct two-stage computation. The second one
is needed only after a positive first-stage row answer. Neither
the request count nor the local cost uses reply validity.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Faithful.Ordinary.Frame

open GI.LogSquared.Affine

open GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary GI.Bound

variable {d : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)
    (fee : ℕ) (f : F.RawServices ht hd)

def rawDirectVisits :=
  ((F.rawLate ht hd fee).requests (F.rawDirectService ht hd f)).map
    (RawRemaining.direct (F := F) (ht := ht) (hd := hd))

def rawDoubleVisits (z : GeneratorCoset F.Fiber) :=
  (((F.originalFrame z).rawLate (F.original_top ht z) hd fee).requests
    (F.rawDoubleService ht hd f z)).map (RawRemaining.double (F := F) (ht := ht) (hd := hd) z)

theorem rawDirect_visits :
    (F.rawResolve ht hd fee .upper).requests f = F.rawDirectVisits ht hd fee f := by
  erw [rawResolve,Query.reindex_requests]
  rfl

theorem rawDouble_visits (w : GeneratorCoset (j.cover.group × j.cover.group))
    (y : GeneratorCoset ((F.earlyStage ht).G w × (F.earlyStage ht).G w)) :
    (F.rawResolve ht hd fee (.paired w y)).requests f =
      F.rawDoubleVisits ht hd fee f ((F.earlyStage ht).pack w y) := by
  erw [rawResolve,Query.reindex_requests]
  rfl

theorem rawLayers_shape :
    let l := (F.rawLayers ht hd fee).requests f
    let direct := F.rawDirectVisits ht hd fee f
    l = direct ∨ ∃ w, l = direct ++ [.rows w] ∨
      ∃ z, l = direct ++ .rows w :: F.rawDoubleVisits ht hd fee f z := by
  rw [F.rawLayers_requests]
  rcases F.rawEarly_shape ht hd fee f with h | ⟨w,h|⟨y,h⟩⟩
  · left
    rw [h,List.flatMap_cons,List.flatMap_nil,List.append_nil,F.rawDirect_visits]
  · refine .inr ⟨w,.inl ?_⟩
    rw [h,List.flatMap_cons,F.rawDirect_visits]
    rfl
  refine .inr ⟨w,.inr ⟨(F.earlyStage ht).pack w y,?_⟩⟩
  rw [h,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    F.rawDirect_visits,F.rawDouble_visits]
  rfl

theorem rawLayers_cost :
    (F.rawLayers ht hd fee).localCost f ≤
      17*fee + Raw.price d j.measure +
        Raw.price d ((2*j.degree+2)^5) := by
  have h := (F.early_price ht fee (F.rawSimulated ht hd fee f)).1
  have hu : (F.rawResolve ht hd fee .upper).localCost f ≤
      6*fee + Raw.price d j.measure := by
    erw [rawResolve,Query.reindex_cost]
    exact F.rawLate_price ht hd fee _
  have hr (w) : (F.rawResolve ht hd fee (.rows w)).localCost f = 0 := rfl
  have hp (w y) : (F.rawResolve ht hd fee (.paired w y)).localCost f ≤
      6*fee + Raw.price d ((2*j.degree+2)^5) := by
    erw [rawResolve,Query.reindex_cost]
    let z := (F.earlyStage ht).pack w y
    exact ((F.originalFrame z).rawLate_price (F.original_top ht z) hd fee _).trans
      (Nat.add_le_add_left (Raw.mono (F.original_size z)) _)
  rw [rawLayers,Query.localCost_substitute]
  change (F.early ht fee).localCost (F.rawSimulated ht hd fee f) +
    ((F.rawEarlyTrace ht hd fee f).map (fun q => (F.rawResolve ht hd fee q).localCost f)).sum ≤ _
  rcases F.rawEarly_shape ht hd fee f with he | ⟨w,he|⟨y,he⟩⟩
  · simp only [he,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · simp only [he,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hr]
    omega
  have := hp w y
  simp only [he,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hr]
  omega

end GI.Faithful.Ordinary.Frame
end
