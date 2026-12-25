module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Controller

@[expose] public section

/-!
# Registered solver with an initial mixed budget

All direct ordinary steps are supplied internally. The remaining
local actions can request further tasks using reached profiles.
The price uses the original input even after many returns.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

universe i

variable {t : Raised.Plan} {hd : 5 ≤ d} {k : ℕ}
    (S : t.Services hd k) (price : Budget t e)
    (D : ∀ {u : Internal d} (F : Frame u), F.Exact → 0 < F.taskMass →
      Controller.{i} F t e hd k)

def schedule : Exact.Schedule t.rules hd S.order where
  build _ F _ _ he h :=
    let hp := F.unfinished_mass hd h.toHard.unfinished
    (D F he hp).execution S price he hp
  correct _ F _ _ he h :=
    let hp := F.unfinished_mass hd h.toHard.unfinished
    ((D F he hp).actions S price he).correct
  balanced _ F _ _ he h :=
    let hp := F.unfinished_mass hd h.toHard.unfinished
    ((D F he hp).actions S price he).balanced
  priced _ F _ _ he h :=
    let hp := F.unfinished_mass hd h.toHard.unfinished
    ((D F he hp).actions S price he).priced

def registered : Exact.Registered t.rules.aggregate d hd S.order :=
  (schedule S price D).registered

theorem registered_correct : (registered S price D).Correct :=
  (schedule S price D).registered_correct

theorem registered_priced : (registered S price D).Priced :=
  (schedule S price D).registered_priced S.models S.estimates

end Mixed

end GI.Faithful.Ordinary.Frame
