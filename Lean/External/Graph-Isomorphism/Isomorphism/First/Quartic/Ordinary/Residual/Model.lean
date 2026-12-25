module

public import GIReduce.Bound.Height.Initial.Scale
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Ordinary.Residual.Schedule
public import Isomorphism.Quartic.Model.Linear

@[expose] public section

/-!
# The hard ordinary branch of the graph program

Instantiate the mixed driver at the exact structural model used by
both passes. The ordinary and auxiliary block codes are the only
machine inputs. Their common certificate is entirely local to
reached jobs of the original mathematical recursion.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Kernels

open GI.Faithful.Ordinary
open GI.Quartic.Large (Entry)

set_option exponentiation.threshold 1024

variable {base : Frame.Raised.Plan} {k : ℕ} (K : Kernels)
    (main : GI.CFSG.Factors) (active : Model.Active base k) (m : ℕ)

def Installed : Prop :=
  ∀ d (hd : 5 ≤ d),
    let S := Frame.Quartic.Model.core base k main hd
    let h := Frame.Quartic.Model.bounds base k
    K.Ready S h S.top (S.dispatch h (active d hd)) m Entry

def residual (ok : K.Installed main active m) :
    Large.Linear.Residual m (Model.hard main active) Entry where
  code := turn m K.code
  A := (turn_bound m K.code (GI.Bound.HeightScale.visitExponent) K.factor K.power).choose
  b := (turn_bound m K.code (GI.Bound.HeightScale.visitExponent) K.factor K.power).choose_spec.choose
  run := by
    intro d hd j F he entry hc hh f hf q v out seen s hs hd'
    let S := Frame.Quartic.Model.core base k main hd
    let h := Frame.Quartic.Model.bounds base k
    have run := K.run S h S.top (S.dispatch h (active d hd)) (ok d hd)
      j F he entry hc hh f hf v out seen s hs hd'
    exact run.mono ((turn_bound m K.code (GI.Bound.HeightScale.visitExponent) K.factor K.power).choose_spec.choose_spec
      (2+d+q.localCost f+v.length) (by omega))

theorem residual_code (ok : K.Installed main active m) :
    (K.residual main active m ok).code =
      .seq (reverseTape m) (.seq (Source.prepare.code (3+m))
        (program m (dispatch K.ordinary K.extra))) := rfl

end GI.Quartic.OrdinaryRAM.Kernels
