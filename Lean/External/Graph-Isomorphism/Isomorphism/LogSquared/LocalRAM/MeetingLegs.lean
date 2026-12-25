module

public import Isomorphism.LogSquared.LocalRAM.MeetingPrice

@[expose] public section

/-! # All three seed obligations at a network using the assembled comparisons -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}

open GI.Quartic.OrdinaryRAM (visiblePacket initialVisible AuxWire Reach)
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame
universe i

variable {u l a b m : ℕ} {x : Job} {main : GI.CFSG}

variable (N : Net.{i} x main c w u l a b m)
    (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)

variable (z : x.OrdinaryAt l)

open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.Tasks
variable {v : Internal x.d} {H : Frame v}


open Sweep GI.Faithful.Linked GI.Faithful.Ordinary.Frame.Mixed

namespace Late

variable {size work calls : ℕ}
    (U : Focused.Early.Space x.F c w u size l)
    (T : Focused.TablesAt x.F c w u size work calls) (fee : ℕ)
    (entry : z.frame.Entry H) (ht : H.Exact)
    (pair : GeneratorCoset (v.cover.group × v.cover.group))
    (he : 0 < l) (extra : N.X.Job → Prop)

open Track
variable {p₀ p₁ : ℕ}
    (V : Focused.TablesAt x.F c w u size (Cost.workFee x.j p₀) (Cost.limit x.j p₁))
    (pay : fee ≤ Cost.workFee x.j p₀)
    (hw : max (Focused.Early.exponent l p₀ * 13) (Joined.rate l a p₀ * 16) ≤ b)
    (hc : Focused.Early.exponent l p₁ * 10 ≤ m)

local notation "Λ₀" => station N h E P f e U V fee

abbrev installed := Joined.pending main z U V fee pay (ordinaryCalls N h z) x.hd he a hw hc
  (Job.pending N h z).affine (Job.pending N h z).twice

variable (link : Job.pending N h z = installed N h z U fee he V pay hw hc)
include link

theorem seeds (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    SeedLegs N h E P f e z ((Λ₀).requests main) := by
  constructor
  · intro q _
    rw [link]
    exact (Λ₀).actual main ((Λ₀).expanded main) z q
  · intro q _
    rw [link]
    exact priced_reply N h E P f e z U fee z.frame.direct_entry z.exact q he V pay hw hc hf
  intro v' q _
  rw [link]
  exact priced_reply N h E P f e z U fee (z.frame.duplicate_entry v')
    (z.frame.original_top z.exact v') q he V pay hw hc hf

include E in
theorem later_keeps (q : (asInput z).Pair) :
    Keeps N h P f e z extra ((Job.pending N h z).later q) := by
  rw [link]
  exact priced_keeps N h E P f e z U fee z.frame.direct_entry z.exact q he extra V pay hw hc

include E in
theorem copied_keeps (v' : GeneratorCoset z.frame.Fiber) (q : ((asInput z).double v').Pair) :
    Keeps N h P f e z extra ((Job.pending N h z).copied v' q) := by
  rw [link]
  exact priced_keeps N h E P f e z U fee (z.frame.duplicate_entry v')
    (z.frame.original_top z.exact v') q he extra V pay hw hc

end Late

end Job

end GI.LogSquared.Wide.Wire
end
