module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Ports

@[expose] public section

/-!
# Registered reduction allowing raised current tops

The controller is requested only at exact, positive roots.
The other branches of the exact solver are independent of this
construction. All prices below depend on the original tariff.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

namespace Plan

universe i

variable (t : Plan) {hd : 5 ≤ d} {k : ℕ}

variable {t}


def Sized (t : Plan) : Prop :=
  ∀ d N, (packetPower t.a).eval (Scales.mk d).P N ≤ t.domain.eval (Scales.mk d).P N

theorem default_size (t : Plan) :
    Sized {t with domain := packetPower t.a} := fun _ _ => le_rfl

namespace Services

variable (S : t.Services hd k) (size : t.Sized)
    (D : ∀ {u : Internal d} (F : Frame u), F.Exact → 0 < F.taskMass → Controller.{i} F t hd k)

def schedule : Exact.Schedule t.rules hd S.order where
  build j F _ _ he h :=
    let hp := F.unfinished_mass hd h.toHard.unfinished
    (D F he hp).execution S he hp (size d j.measure)
  correct _ F _ _ he h :=
    let hp := F.unfinished_mass hd h.toHard.unfinished
    ((D F he hp).actions S he).correct
  balanced _ F _ _ he h :=
    let hp := F.unfinished_mass hd h.toHard.unfinished
    ((D F he hp).actions S he).balanced
  priced _ F _ _ he h :=
    let hp := F.unfinished_mass hd h.toHard.unfinished
    ((D F he hp).actions S he).priced

def registered : Exact.Registered t.rules.aggregate d hd S.order :=
  (S.schedule size D).registered

theorem registered_correct : (S.registered size D).Correct :=
  (S.schedule size D).registered_correct

theorem registered_priced : (S.registered size D).Priced :=
  (S.schedule size D).registered_priced S.models S.estimates

end Services

end Plan

end Raised

end GI.Faithful.Ordinary.Frame
