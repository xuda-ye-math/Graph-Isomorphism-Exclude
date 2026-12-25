module

public import Isomorphism.LogSquared.LocalRAM.MeetingExpanded

@[expose] public section

/-! # Embedding the expanded comparison in the common network budget -/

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

abbrev priced :=
  (Joined.later main z entry U V fee pay (ordinaryCalls N h z) x.hd he a ht pair).price
    (Cost.embed ((le_max_right _ _).trans hw) ((le_max_right _ _).trans hw)) (Joined.more hc)

include E in
theorem priced_keeps : Keeps N h P f e z extra
    (priced N h z U fee entry ht pair he V pay hw hc) := by
  unfold priced Joined.later
  apply Keeps.price
  apply Keeps.price
  exact expanded_keeps N h E P f e z U V fee entry ht pair he extra

theorem priced_reply (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    Covered N h E P f e z (priced N h z U fee entry ht pair he V pay hw hc)
      ((Λ₀).expanded main (run N h E P f e z U V fee entry ht pair).row) := by
  unfold priced Joined.later
  apply Local.Supports.price
  apply Local.Supports.price
  exact expanded_reply N h E P f e z U V fee entry ht pair he hf

end Late

end Job

end GI.LogSquared.Wide.Wire
end
