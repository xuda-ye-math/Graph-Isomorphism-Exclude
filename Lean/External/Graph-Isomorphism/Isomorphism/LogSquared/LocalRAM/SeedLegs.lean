module

public import Isomorphism.LogSquared.LocalRAM.SeedPlayer

@[expose] public section

/-! # Initial scripts at the three row sites of an ordinary node -/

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

abbrev directRow (p : (asInput z).Pair) : Row := ⟨asInput z,p⟩
abbrev copiedRow (v' : GeneratorCoset z.frame.Fiber) (p : ((asInput z).double v').Pair) : Row :=
  ⟨⟨x.d,x.hd,z.frame.originalPair v',z.frame.originalFrame v',
      z.frame.original_top z.exact v',x.j.measure⟩,p⟩

structure SeedLegs : Prop where
  first : ∀ p, RawRemaining.rows p ∈ asked N h P f e z →
    S.short (directRow z p) (((pending N h z).first p).body.run (x.supply P f e))
      (events ((pending N h z).first p).body (x.supply P f e)
        (Local.outside (encoding N h E).wire (x.supply P f e)))
  later : ∀ p, RawRemaining.direct (.layer (.rows p)) ∈ asked N h P f e z →
    Covered N h E P f e z ((pending N h z).later p) (S.long (directRow z p))
  copied : ∀ v' p, RawRemaining.double v' (.layer (.rows p)) ∈ asked N h P f e z →
    Covered N h E P f e z ((pending N h z).copied v' p) (S.long (copiedRow z v' p))

structure AffineLegs : Prop where
  direct : ∀ q : GI.LogSquared.Affine.Raw.Item z.frame x.hd,
    RawRemaining.direct (ht := z.exact) (.affine q) ∈ asked N h P f e z →
    Covered N h E P f e z ((pending N h z).affine q) (aff (asInput z) q)
  twice : ∀ v' (q : GI.LogSquared.Affine.Raw.Item (z.frame.originalFrame v') x.hd),
    RawRemaining.double v' (.affine q) ∈ asked N h P f e z →
    Covered N h E P f e z ((pending N h z).twice v' q) (aff ((asInput z).double v') q)

end Job

end GI.LogSquared.Wide.Wire
end
