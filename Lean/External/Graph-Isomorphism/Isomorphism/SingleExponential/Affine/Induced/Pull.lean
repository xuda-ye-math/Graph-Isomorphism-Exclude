module

public import Isomorphism.Quartic.Affine.Induced.Pull
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Induced.Interface
public import Isomorphism.SingleExponential.Affine.Short.Interface

@[expose] public section

/-!
# One short call followed by pullback
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

theorem singleExponentialPulls {i b : ℕ} {E : Short.Engine} (h : Descent.SingleExponentialIntersections i b E) :
    SingleExponentialPulls i b E := by
  intro α z k
  let call := h.singleExponentialShort (fun a => (z a).source) (fun a => (z a).target)
    (fun a => (z a).hd) (fun a => (z a).hN) (fun a => (z a).hn) (id : α → α) (k+1)
  let p := call.framed (fun a => (z a).input)
  refine Flow.seq (Flow.word ?_) (p.seq (Flow.word ?_))
  · have hw := Restrict.input (Pull.input ∘ z)
    exact (Fields.frame_word hw).append (Known.read (z := z) hw).ask
  have hw := Restrict.input (fun a =>
    Driver.frame (z a).input ++ Meet.tag ((z a).answer E))
  obtain ⟨ha,hb⟩ := Fields.split hw
  exact (Known.read (z := z) ha).answer E hb

end GI.RAM.First.Quartic.Inflation.Affine.Induced
