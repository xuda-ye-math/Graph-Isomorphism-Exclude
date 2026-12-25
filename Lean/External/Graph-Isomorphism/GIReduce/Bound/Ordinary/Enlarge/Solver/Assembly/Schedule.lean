module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Assembly.Controller

@[expose] public section

/-!
# A registered solver from the mixed local controllers

The controller is requested only at exact, positive roots.
The other branches of the exact solver are independent of this
construction. All prices below depend on the original tariff.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Tariff

open GI.Bound GI.Tasks GI.Faithful.Inflated

universe i

variable {d k : ℕ} {j : Internal d} {R : Frame j} {t : Tariff} {hd : 5 ≤ d}


def Sized (t : Tariff) : Prop :=
  ∀ d N, (packetPower t.a).eval (Scales.mk d).P N ≤ t.domain.eval (Scales.mk d).P N

theorem default_size (t : Tariff) :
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
    ((D F he hp).actions S).correct
  balanced _ F _ _ he h :=
    let hp := F.unfinished_mass hd h.toHard.unfinished
    ((D F he hp).actions S).balanced
  priced _ F _ _ he h :=
    let hp := F.unfinished_mass hd h.toHard.unfinished
    ((D F he hp).actions S).priced

def registered : Exact.Registered t.rules.aggregate d hd S.order :=
  (S.schedule size D).registered

theorem registered_correct : (S.registered size D).Correct :=
  (S.schedule size D).registered_correct

theorem registered_priced : (S.registered size D).Priced :=
  (S.schedule size D).registered_priced S.models S.estimates

end Services

end GI.Faithful.Ordinary.Frame.Tariff
