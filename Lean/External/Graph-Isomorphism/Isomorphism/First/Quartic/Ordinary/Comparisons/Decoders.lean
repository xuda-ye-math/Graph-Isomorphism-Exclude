module

public import Isomorphism.First.Quartic.Ordinary.RowProgram.Finish
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Combine
public import Isomorphism.First.Quartic.Ordinary.Layers.Access
public import Isomorphism.First.Quartic.Ordinary.Layers.Height

@[expose] public section

/-!
# The two final decoders at the three actual comparison sites

The same pointwise invariant supplies eligibility of the original
frame and every duplicated frame. The decoder contracts quantify over
every state of the actual dialogue, including failed restoration calls.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Faithful GI.Faithful.Ordinary

namespace Entry

variable (a : Site)

abbrev layer : Layers.Input := ⟨a.d,a.hd,a.y.job,a.y.frame,a.y.exact,a.j.measure⟩

theorem eligible (hp : FrameTable.Pointwise a.y.frame) :
    Layers.Ready Layers.eligible (layer a) :=
  Layers.eligible_both (layer a) a.y.positive hp

def base (hp : FrameTable.Pointwise a.y.frame)
    (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group)) (b : Bool) : Entry b :=
  ⟨⟨a.d,a.hd,a.y.job,a.y.frame,a.y.exact,w,a.j.measure⟩,(eligible a hp).1.1,hp⟩

def copy (hp : FrameTable.Pointwise a.y.frame)
    (z : GeneratorCoset a.y.frame.Fiber)
    (w : GeneratorCoset ((a.y.frame.originalPair z).cover.group ×
      (a.y.frame.originalPair z).cover.group)) : Entry true :=
  ⟨⟨a.d,a.hd,a.y.frame.originalPair z,a.y.frame.originalFrame z,
    a.y.frame.original_top a.y.exact z,w,a.j.measure⟩,
    ((eligible a hp).2 z).1,((eligible a hp).2 z).2⟩

end Entry

def Decoder (r : Code) (k : ℕ) {a : Site} (p : Plan a) : Prop :=
  ∀ z, r.Runs k a.d (p.dialogue.stored z) (p.final z)

structure Decoders (k : ℕ) where
  first : Code
  last : Code
  early : ∀ (a : Site), FrameTable.Pointwise a.y.frame →
    ∀ w, Decoder first k (Early.plan a w)
  direct : ∀ (a : Site), FrameTable.Pointwise a.y.frame →
    ∀ w, Decoder last k (Late.direct a w).plan
  copy : ∀ (a : Site), FrameTable.Pointwise a.y.frame →
    ∀ z w, Decoder last k (Late.copy a z w).plan

theorem decoders (k : ℕ) : Nonempty (Decoders k) := by
  obtain ⟨p,hp⟩ := early_finish Layers.heightOperations k
  obtain ⟨q,hq⟩ := late_finish Layers.heightOperations k
  exact ⟨⟨p,q,fun a h w => hp (Entry.base a h w false),
    fun a h w => hq (Entry.base a h w true),fun a h z w => hq (Entry.copy a h z w)⟩⟩

end GI.Quartic.OrdinaryRAM.Regular.Comparison

