module

public import GIReduce.LogSquared.Coordinates.PlaneCut

@[expose] public section

/-! # Recover the schedule frame and the next restricted action after four cuts -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Orthogonal GI.LogSquared.Models GI.LogSquared.Classical
open GI.FiniteAlgebra Module
namespace PlaneScan
variable {F : Type} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}

namespace Stage
variable [DecidableEq F] [Finite F] (S : Stage A)

variable (h : 20 ≤ S.dim)

def frame : Polar.Frame S.Q (S.three h).Q :=
  Polar.triple (S.plane (by omega))
    ((S.one h).plane (by have := S.one_bound h; omega))
    ((S.two h).plane (by have := S.two_bound h; omega))

theorem counted : Polar.Counted (S.frame h) :=
  Polar.counted_triple (S.plane (by omega))
    ((S.one h).plane (by have := S.one_bound h; omega))
    ((S.two h).plane (by have := S.two_bound h; omega))

def fourth : Plane (S.three h).Q := (S.three h).plane (by have := S.three_bound h; omega)

def schedule (k : ℕ) (hk : S.dim ≤ k) :=
  PlaneScan.build F k S.Q S.table.rows S.table.all S.regular hk

def continueWith (k : ℕ) (hk : S.dim ≤ k+1) : Polar.Schedule F S.Q :=
  Polar.Schedule.next (S.frame h) (S.counted h) S.regular (S.three h).regular h (S.fourth h)
    ((S.four h).schedule k (by have := S.four_dim h; omega))

theorem continuation (k : ℕ) (hk : S.dim ≤ k+1) :
    S.schedule (k+1) hk = S.continueWith h k hk := by
  have e : S.schedule (k+1) hk =
      if u : S.dim ≤ 19 then Polar.Schedule.last u
      else S.continueWith (by omega) k hk := by
    rw [schedule,PlaneScan.build]
    rfl
  rw [e,dite_eq_right (by omega : ¬S.dim ≤ 19)]

end Stage
end PlaneScan
end GI.LogSquared.Coordinates.Native
end
