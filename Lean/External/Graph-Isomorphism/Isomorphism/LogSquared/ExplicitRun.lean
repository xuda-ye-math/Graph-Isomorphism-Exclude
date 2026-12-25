module

public import Isomorphism.LogSquared.ExplicitReady

@[expose] public section

/-!
# A common dialogue for intersections, tables and strings

The action kernel and the denominator are unrestricted. Every request
uses the composition bound of the visible quotient.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit
open GI.Faithful GI.Vector.Homogeneous.Terminal
variable {v n d : ℕ} {c : Cover (Fin v)}

variable (main : CFSG) (hd : 5 ≤ d) (hc : GammaHat d c.denote)
    (q : Request c) (f : Matching.Replies d)

def hint : Hint d (presentation d c) c.project :=
  Matching.base d _ _ c.project_surjective hc c.relations
    (c.denominator_generated.trans c.ker_project.symm)

def play : Matching.Script d (Reply c) :=
  Matching.solve (hint hc) main hd (Nat.le_add_right _ _) (prepare q).visible

theorem play_correct (hf : ∀ j ∈ (play main hd hc q).requests f, j.Good (f j)) :
    Complete c q.solutions ((play main hd hc q).run f) :=
  ready_correct q _ (Matching.solve_correct (hint hc) main hd (Nat.le_add_right _ _)
    (prepare q).visible f hf)

theorem play_shape (j : Internal d) (hj : j ∈ (play main hd hc q).requests f) :
    Matching.Reached d v j :=
  Matching.solve_shape (hint hc) main hd (Nat.le_add_right _ _) (prepare q).visible f j hj

theorem play_total {a b : ℕ} (cost : Internal d → ℕ)
    (hp : ∀ j, Matching.Reached d v j → cost j ≤ LogSquaredBudget a b (size d c q) d) :
    (play main hd hc q).totalCost f cost ≤
      LogSquaredBudget (Matching.totalA Matching.rates a)
        (Matching.totalB Matching.rates (Matching.packetPower 1) b) (size d c q) d :=
  Matching.total (hint hc) main hd (Nat.le_add_right _ _) (prepare q).visible f
    (ready_size q d) cost hp

end GI.LogSquared.Explicit
end
