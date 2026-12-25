module

public import GIReduce.LogSquared.Coordinates.PolarCount
public import GIReduce.LogSquared.Coordinates.PolarRead

@[expose] public section

/-! # Restrict a complete vector table without changing order or duplicating entries -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Orthogonal GI.LogSquared.Models QuadraticMap Module

namespace PlaneScan
variable {F W : Type} [Field F] [DecidableEq F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W} (P : Plane Q)

def inside (P : Plane Q) (z : W) : Bool :=
  decide (polar Q P.u z = 0 ∧ polar Q P.v z = 0)

theorem tail_map (s : List W) :
    (tail s P).map Subtype.val = s.filter (inside P) := by
  unfold tail
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : polar Q P.u x = 0 ∧ polar Q P.v x = 0
    · rw [List.filterMap_cons,restrict,dite_eq_left h,List.filter_cons,
        ite_eq_left (show inside P x = true from decide_eq_true h)]
      simp only [List.map_cons,ih]
    · rw [List.filterMap_cons,restrict,dite_eq_right h,List.filter_cons,
        ite_eq_right (show ¬inside P x = true from mt of_decide_eq_true h)]
      exact ih

def residual (t : CoverTable W) : CoverTable P.rest where
  rows := tail t.rows P
  all := full _ P t.all
  unique := by
    apply List.Nodup.of_map Subtype.val
    rw [tail_map]
    exact t.unique.filter _

variable [Finite F] [Finite W]

theorem found (s : List W) (hs : ∀ x, x ∈ s)
    (hq : Q.polarBilin.Nondegenerate) (hd : 3 ≤ finrank F W) :
    (s.product s).find? (test Q) = some ((first Q s hs hq hd).u,(first Q s hs hq hd).v) := by
  change (s ×ˢ s).find? (test Q) = some (pick Q s)
  have h := (success Q s hs hq hd).2.2
  unfold pick at h ⊢
  cases e : (s ×ˢ s).find? (test Q) with
  | some a => rfl
  | none =>
    rw [e] at h
    simp at h

end PlaneScan
end GI.LogSquared.Coordinates.Native
end
