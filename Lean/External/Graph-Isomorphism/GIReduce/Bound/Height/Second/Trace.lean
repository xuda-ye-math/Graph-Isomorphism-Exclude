module

public import GIReduce.Bound.Height.Second.Abelian

@[expose] public section

/-!
# Shape and cost of the expanded structural trace

There is always one direct two-stage computation. The second one
is needed only after a positive first-stage row answer. Neither
the request count nor the local cost uses reply validity.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary GI.Bound

variable {d k b : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)
    (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ) (f : F.Services ht hd k)

def directVisits :=
  ((F.late ht hd A ha fee).requests (F.directService ht hd f)).map
    (Remaining.direct (F := F) (ht := ht) (hd := hd) (k := k))

def doubleVisits (z : GeneratorCoset F.Fiber) :=
  (((F.originalFrame z).late (F.original_top ht z) hd A ha fee).requests
    (F.doubleService ht hd f z)).map (Remaining.double (F := F) (ht := ht) (hd := hd) (k := k) z)

theorem direct_visits :
    (F.resolve ht hd A ha fee .upper).requests f = F.directVisits ht hd A ha fee f := by
  erw [resolve,Query.reindex_requests]
  rfl

theorem double_visits (w : GeneratorCoset (j.cover.group × j.cover.group))
    (y : GeneratorCoset ((F.earlyStage ht).G w × (F.earlyStage ht).G w)) :
    (F.resolve ht hd A ha fee (.paired w y)).requests f =
      F.doubleVisits ht hd A ha fee f ((F.earlyStage ht).pack w y) := by
  erw [resolve,Query.reindex_requests]
  rfl

theorem layers_shape :
    let l := (F.layers ht hd A ha fee).requests f
    let direct := F.directVisits ht hd A ha fee f
    l = direct ∨ ∃ w, l = direct ++ [.rows w] ∨
      ∃ z, l = direct ++ .rows w :: F.doubleVisits ht hd A ha fee f z := by
  rw [F.layers_requests]
  rcases F.early_shape ht hd A ha fee f with h | ⟨w,h|⟨y,h⟩⟩
  · left
    rw [h,List.flatMap_cons,List.flatMap_nil,List.append_nil,F.direct_visits]
  · refine .inr ⟨w,.inl ?_⟩
    rw [h,List.flatMap_cons,F.direct_visits]
    rfl
  refine .inr ⟨w,.inr ⟨(F.earlyStage ht).pack w y,?_⟩⟩
  rw [h,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    F.direct_visits,F.double_visits]
  rfl

theorem original_size (z : GeneratorCoset F.Fiber) :
    (F.originalPair z).measure ≤ (2*j.degree+2)^5 :=
  F.paired_size _ _ _ z

theorem layers_cost :
    (F.layers ht hd A ha fee).localCost f ≤
      17*fee + (Series.price b).eval (Scales.mk d).F j.measure +
        (Series.price b).eval (Scales.mk d).F ((2*j.degree+2)^5) := by
  have h := (F.early_price ht fee (F.simulated ht hd A ha fee f)).1
  have hu : (F.resolve ht hd A ha fee .upper).localCost f ≤
      6*fee + (Series.price b).eval (Scales.mk d).F j.measure := by
    erw [resolve,Query.reindex_cost]
    exact F.late_price ht hd A ha fee _
  have hr (w) : (F.resolve ht hd A ha fee (.rows w)).localCost f = 0 := rfl
  have hp (w y) : (F.resolve ht hd A ha fee (.paired w y)).localCost f ≤
      6*fee + (Series.price b).eval (Scales.mk d).F ((2*j.degree+2)^5) := by
    erw [resolve,Query.reindex_cost]
    let z := (F.earlyStage ht).pack w y
    exact ((F.originalFrame z).late_price (F.original_top ht z) hd A ha fee _).trans
      (Nat.add_le_add_left (Monomial.mono_size _ _ (F.original_size z)) _)
  rw [layers,Query.localCost_substitute]
  change (F.early ht fee).localCost (F.simulated ht hd A ha fee f) +
    ((F.earlyTrace ht hd A ha fee f).map (fun q => (F.resolve ht hd A ha fee q).localCost f)).sum ≤ _
  rcases F.early_shape ht hd A ha fee f with he | ⟨w,he|⟨y,he⟩⟩
  · simp only [he,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · simp only [he,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hr]
    omega
  have := hp w y
  simp only [he,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hr]
  omega

end GI.Faithful.Ordinary.Frame
