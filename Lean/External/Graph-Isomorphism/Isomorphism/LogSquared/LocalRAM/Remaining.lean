module

public import Isomorphism.LogSquared.LocalRAM.UpperLegs

@[expose] public section

/-!
# The remaining ordinary services before budget adjustments

The affine guard is needed only on an issued query. The two copies
carry distinct intervals, answers and scripts.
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

abbrev pending := N.regular z (ordinaryCalls N h z)

abbrev firstPiece (w' : (asInput z).Pair) :=
  (pending N h z).early N.reserve N.enough (N.fee z) a w'

abbrev laterPiece (w' : (asInput z).Pair) :=
  Track.latePiece (ordinaryCalls N h z) main x.hd N.reserve N.enough (N.fee z) a
    z.exact z.frame.direct_entry (pending N h z).later w'

abbrev copyPiece (v' : GeneratorCoset z.frame.Fiber) (w' : ((asInput z).double v').Pair) :=
  Track.latePiece (ordinaryCalls N h z) main x.hd N.reserve N.enough (N.fee z) a
    (z.frame.original_top z.exact v') (z.frame.duplicate_entry v') ((pending N h z).copied v') w'

structure ResidualLegs : Prop where
  first : ∀ p, RawRemaining.rows p ∈ asked N h P f e z →
    Covered N h E P f e z (firstPiece N h z p)
    (B.row (asInput z) false p)
  later : ∀ p, RawRemaining.direct (.layer (.rows p)) ∈ asked N h P f e z →
    Covered N h E P f e z (laterPiece N h z p)
    (B.row (asInput z) true p)
  copied : ∀ v' p, RawRemaining.double v' (.layer (.rows p)) ∈ asked N h P f e z →
    Covered N h E P f e z (copyPiece N h z v' p)
    (B.row ((asInput z).double v') true p)
  affine : ∀ q : GI.LogSquared.Affine.Raw.Item z.frame x.hd,
    RawRemaining.direct (ht := z.exact) (.affine q) ∈ asked N h P f e z →
    Covered N h E P f e z ((pending N h z).affine q) (B.affine (asInput z) q)
  twice : ∀ v' (q : GI.LogSquared.Affine.Raw.Item (z.frame.originalFrame v') x.hd),
    RawRemaining.double v' (.affine q) ∈ asked N h P f e z →
    Covered N h E P f e z ((pending N h z).twice v' q) (B.affine ((asInput z).double v') q)

end Job

end GI.LogSquared.Wide.Wire
end
