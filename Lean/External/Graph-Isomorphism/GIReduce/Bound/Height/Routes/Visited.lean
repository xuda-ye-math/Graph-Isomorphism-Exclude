module

public import GIReduce.Bound.Height.Routes.Interval

@[expose] public section

/-!
# Interval certificates for the routed callbacks

The interval assertion is needed only for module questions. Upper
exits and projected restorations cannot introduce any such question.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Inflated

variable {d a k b : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}
    {r : Tables.Rates} {c : Rules}

namespace Route

theorem upper_inside {u : Internal d} {copies : ℕ}
    (H : Frame u) (edge : F.UpperEdge H copies) (hc : copies ≤ 4)
    (p : F.Pending ht hd k) (hp : p ∈ upperVisits H edge hc ht hd k) : p.Inside := by
  unfold upperVisits at hp
  split at hp
  · contradiction
  obtain rfl := List.mem_singleton.mp hp
  trivial

theorem early_inside (ord : Simple.ExceptionalOrder.{0} d a) (T : Tables.Reduction r d)
    (U : Stage.Resources a r c j) (recursiveCalls : F.Recalls ht hd k c)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (f : F.ShortAnswers c)
    (p : F.Pending ht hd k) (hp : p ∈ earlyVisits ord T U recursiveCalls w f) : p.Inside := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  trivial

end Route

variable (F ht hd) (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ)
    (R : Router j a r c) (recursiveCalls : F.Recalls ht hd k c) (f : F.ShortAnswers c)

set_option maxHeartbeats 420000 in
theorem routing_inside (q : F.Remaining ht hd k) (hq : q.Inside)
    (p : F.Pending ht hd k) (hp : p ∈ (F.routing ht hd R recursiveCalls q).visits f) :
    p.Inside := by
  unfold routing at hp
  cases q with
  | rows w =>
    erw [routeLayer,Route.early] at hp
    dsimp only at hp
    exact Route.early_inside R.order R.tables R.resources recursiveCalls w f p hp
  | direct q =>
    cases q with
    | affine q =>
      erw [routeLayer,Route.forward] at hp
      dsimp only at hp
      change p ∈ [.affine q] at hp
      obtain rfl := List.mem_singleton.mp hp
      exact hq
    | layer q =>
      cases q with
      | upper =>
        erw [routeLayer.eq_1,Route.upper] at hp
        dsimp only at hp
        exact Route.upper_inside _ F.direct_edge (by decide) p hp
      | paired w y =>
        erw [routeLayer.eq_2,Route.upper] at hp
        dsimp only at hp
        exact Route.upper_inside _ (F.paired_edge ((F.lateStage ht).pack w y)) (by decide) p hp
      | rows w =>
        erw [routeLayer.eq_3,Route.forward] at hp
        dsimp only at hp
        change p ∈ [.late w] at hp
        obtain rfl := List.mem_singleton.mp hp
        trivial
  | double z q =>
    cases q with
    | affine q =>
      erw [routeLayer.eq_9,Route.forward] at hp
      dsimp only at hp
      change p ∈ [.affineCopy z q] at hp
      obtain rfl := List.mem_singleton.mp hp
      exact hq
    | layer q =>
      cases q with
      | upper =>
        erw [routeLayer.eq_6,Route.upper] at hp
        dsimp only at hp
        exact Route.upper_inside _ (F.copy_direct_edge z) (by decide) p hp
      | paired w y =>
        erw [routeLayer.eq_7,Route.upper] at hp
        dsimp only at hp
        let s := (F.originalFrame z).lateStage (F.original_top ht z)
        exact Route.upper_inside _ (F.copy_paired_edge z (s.pack w y)) (by decide) p hp
      | rows w =>
        erw [routeLayer.eq_8,Route.forward] at hp
        dsimp only at hp
        change p ∈ [.lateCopy z w] at hp
        obtain rfl := List.mem_singleton.mp hp
        trivial

theorem visited_inside (p : F.Pending ht hd k)
    (hp : p ∈ F.visited ht hd A ha fee R recursiveCalls f) : p.Inside := by
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp hp
  exact F.routing_inside ht hd R recursiveCalls f q
    (F.layers_inside ht hd A ha fee (F.routedAnswers ht hd R recursiveCalls f) q hq) p h

end GI.Faithful.Ordinary.Frame
