module

public import Isomorphism.Quartic.Affine.Induced.Output
public import Isomorphism.Quartic.Affine.Short.Interface

@[expose] public section

/-!
# One short call followed by pullback

The RAM program stores the original input in a private frame while
solving the intersection and retrieves it before paired sifting.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

theorem pulls {i b : ℕ} {E : Short.Engine} (h : Descent.Intersections i b E) :
    Pulls i b E := by
  intro α z k
  let call := h.short (fun a => (z a).source) (fun a => (z a).target)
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
