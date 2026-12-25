module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Early

@[expose] public section

/-!
# Mixed-scope routing of the two-stage structural requests

Each of the original and doubled upper cases is resolved by its
terminal test. Later rows and affine equations remain pending in
the original scope. Early rows use the paired projection and the
two restoration callbacks.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Bridge

open GI.Bound GI.Tasks

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    (B : R.Bridge F C c) {a k b : ℕ} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    (L : Router u a r c)
    (recursiveCalls : ∀ p : F.Pending ht hd k, R.ShortProgram C p.Reply)
    (f : R.ShortAnswers C)


def route : (q : F.Remaining ht hd k) → B.Replay recursiveCalls q.Reply
  | .direct (.layer .upper) => B.upper L.resources recursiveCalls _ F.direct_edge (by decide)
  | .direct (.layer (.paired w y)) =>
    B.upper L.resources recursiveCalls _ (F.paired_edge ((F.lateStage ht).pack w y)) (by decide)
  | .direct (.layer (.rows w)) => B.call recursiveCalls (.late w)
  | .direct (.affine q) => B.call recursiveCalls (.affine q)
  | .rows w => B.early L.resources recursiveCalls w L.order L.tables
  | .double z (.layer .upper) =>
    B.upper L.resources recursiveCalls _ (F.copy_direct_edge z) (by decide)
  | .double z (.layer (.paired w y)) =>
    let s := (F.originalFrame z).lateStage (F.original_top ht z)
    B.upper L.resources recursiveCalls _ (F.copy_paired_edge z (s.pack w y)) (by decide)
  | .double z (.layer (.rows w)) => B.call recursiveCalls (.lateCopy z w)
  | .double z (.affine q) => B.call recursiveCalls (.affineCopy z q)

set_option maxHeartbeats 490000 in
theorem route_local (q : F.Remaining ht hd k) :
    (B.route L recursiveCalls q).view f = (F.routing ht hd L (snapshot recursiveCalls f) q).program ∧
    (B.route L recursiveCalls q).visits f =
      (F.routing ht hd L (snapshot recursiveCalls f) q).visits (B.see f) := by
  unfold routing
  cases q with
  | rows w =>
    erw [route.eq_5,routeLayer.eq_5,Route.early]
    dsimp only
    exact ⟨B.early_view L.resources recursiveCalls f w L.order L.tables,
      B.early_visits L.resources recursiveCalls f w L.order L.tables⟩
  | direct q =>
    cases q with
    | affine _ => erw [route,routeLayer,Route.forward]; exact ⟨rfl,rfl⟩
    | layer q =>
      cases q with
      | rows _ => erw [route,routeLayer,Route.forward]; exact ⟨rfl,rfl⟩
      | upper =>
        erw [route.eq_1,routeLayer.eq_1,Route.upper]
        dsimp only
        exact ⟨B.upper_view L.resources recursiveCalls f _ F.direct_edge (by decide),
          B.upper_visits L.resources recursiveCalls f _ F.direct_edge (by decide)⟩
      | paired w y =>
        erw [route.eq_2,routeLayer.eq_2,Route.upper]
        dsimp only
        let e := F.paired_edge ((F.lateStage ht).pack w y)
        exact ⟨B.upper_view L.resources recursiveCalls f _ e (by decide),
          B.upper_visits L.resources recursiveCalls f _ e (by decide)⟩
  | double z q =>
    cases q with
    | affine _ => erw [route,routeLayer,Route.forward]; exact ⟨rfl,rfl⟩
    | layer q =>
      cases q with
      | rows _ => erw [route,routeLayer,Route.forward]; exact ⟨rfl,rfl⟩
      | upper =>
        erw [route.eq_6,routeLayer.eq_6,Route.upper]
        dsimp only
        exact ⟨B.upper_view L.resources recursiveCalls f _ (F.copy_direct_edge z) (by decide),
          B.upper_visits L.resources recursiveCalls f _ (F.copy_direct_edge z) (by decide)⟩
      | paired w y =>
        erw [route.eq_7,routeLayer.eq_7,Route.upper]
        dsimp only
        let s := (F.originalFrame z).lateStage (F.original_top ht z)
        let e := F.copy_paired_edge z (s.pack w y)
        exact ⟨B.upper_view L.resources recursiveCalls f _ e (by decide),
          B.upper_visits L.resources recursiveCalls f _ e (by decide)⟩

end GI.Faithful.Ordinary.Frame.Bridge
