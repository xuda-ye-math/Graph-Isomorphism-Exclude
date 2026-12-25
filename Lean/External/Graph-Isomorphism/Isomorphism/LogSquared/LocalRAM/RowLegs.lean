module

public import Isomorphism.LogSquared.LocalRAM.SeedLegs

@[expose] public section

/-! # The initial comparisons suffice for all three requested rows -/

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

open Bilateral

variable (S : Seeds) (aff : AffineSpec)

variable (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))

include hf

variable (seed : SeedLegs N h E P f e z S)

include seed

theorem seed_short (p : (asInput z).Pair) (hp : RawRemaining.rows p ∈ asked N h P f e z) :
    Covered N h E P f e z (firstPiece N h z p)
      ((S.policy main x.d aff).row (asInput z) false p) := by
  have ok := early_trace N h E P f e z hf p (S.short (directRow z p)) (seed.first p hp)
  exact Local.Supports.imp ok (fun _ _ a => ⟨rfl,a⟩)

omit seed in
theorem on_frame {work calls : ℕ} (ht : H.Exact) (entry : z.frame.Entry H)
    (L : Track.Later (ordinaryCalls N h z) main H ht work calls)
    (p : (childInput (x := x) H ht).Pair)
    (hi : Covered N h E P f e z (L p) (S.long ⟨childInput (x := x) H ht,p⟩)) :
    Covered N h E P f e z
      (Track.latePiece (ordinaryCalls N h z) main x.hd N.reserve N.enough (N.fee z) a ht entry L p)
      ((S.policy main x.d aff).row (childInput (x := x) H ht) true p) := by
  unfold Covered Track.latePiece
  apply Local.Supports.price
  apply Local.Supports.imp (expanded_trace N h E P f e z hf entry
    (H.lateStage ht) p _ _ _ (S.long ⟨childInput (x := x) H ht,p⟩) hi)
  exact fun _ _ a => ⟨rfl,a⟩

theorem seed_direct (p : (asInput z).Pair)
    (hp : RawRemaining.direct (.layer (.rows p)) ∈ asked N h P f e z) :
    Covered N h E P f e z (laterPiece N h z p)
      ((S.policy main x.d aff).row (asInput z) true p) := by
  exact on_frame N h E P f e z S aff hf z.exact z.frame.direct_entry
    (pending N h z).later p (seed.later p hp)

theorem seed_copy (v' : GeneratorCoset z.frame.Fiber) (p : ((asInput z).double v').Pair)
    (hp : RawRemaining.double v' (.layer (.rows p)) ∈ asked N h P f e z) :
    Covered N h E P f e z (copyPiece N h z v' p)
      ((S.policy main x.d aff).row ((asInput z).double v') true p) := by
  unfold GI.Quartic.OrdinaryRAM.Regular.Layers.Input.double
  exact on_frame N h E P f e z S aff hf (z.frame.original_top z.exact v')
    (z.frame.duplicate_entry v') ((pending N h z).copied v') p (seed.copied v' p hp)

theorem legs_of_seeds (affine : AffineLegs N h E P f e z aff) :
    ResidualLegs N h E P f e z (S.policy main x.d aff) :=
  ⟨seed_short N h E P f e z S aff hf seed,seed_direct N h E P f e z S aff hf seed,
    seed_copy N h E P f e z S aff hf seed,affine.direct,affine.twice⟩

end Job

end GI.LogSquared.Wide.Wire
end
