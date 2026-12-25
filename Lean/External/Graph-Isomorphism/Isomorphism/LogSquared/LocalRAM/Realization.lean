module

public import Isomorphism.LogSquared.LocalRAM.Remaining

@[expose] public section

/-!
# From the row and affine fragments to every leg on the executed path
-/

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

variable (B : Pass.Policy)
variable (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (he : B.upper = Exit.accepts x.d)

include hf he in
theorem all_legs (r : ResidualLegs N h E P f e z B)
    (q : Leg z) (hq : q ∈ asked N h P f e z) :
    LegOK N h E P f e z B q := by
  cases q with
  | rows p =>
    unfold LegOK legs Covered
    dsimp only [Track.Pending.choose]
    apply Local.Supports.adapt
    exact r.first p hq
  | direct q =>
    cases q with
    | affine j =>
      unfold LegOK legs Covered
      dsimp only [Track.Pending.choose]
      apply Local.Supports.price
      exact r.affine j hq
    | layer q =>
      cases q with
      | upper => exact direct_ok N h E P f e z B hf he
      | paired p t => exact paired_ok N h E P f e z B hf he p t
      | rows p =>
        unfold LegOK legs Covered
        dsimp only [Track.Pending.choose]
        apply Local.Supports.adapt
        exact r.later p hq
  | double v' q =>
    cases q with
    | affine j =>
      unfold LegOK legs Covered
      dsimp only [Track.Pending.choose]
      apply Local.Supports.price
      exact r.twice v' j hq
    | layer q =>
      cases q with
      | upper => exact copy_direct_ok N h E P f e z B hf he v'
      | paired p t => exact copy_paired_ok N h E P f e z B hf he v' p t
      | rows p =>
        unfold LegOK legs Covered
        dsimp only [Track.Pending.choose]
        apply Local.Supports.adapt
        exact r.copied v' p hq

include hf he in
theorem realized_of_residual (r : ∀ t : x.OrdinaryAt l, Used N h P f e (.inl t) →
    ResidualLegs N h E P f e t B) :
    Realized N h E P f e (fun t q => B.leg (asInput t) q (supplied N h P f e t q)) := by
  intro t ht q hq
  exact all_legs N h E P f e t B hf he (r t ht) q hq

end Job

end GI.LogSquared.Wide.Wire
end
