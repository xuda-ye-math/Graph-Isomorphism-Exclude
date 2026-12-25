module

public import Isomorphism.LogSquared.CompactRAM.Network

@[expose] public section

/-! # Only three affine programs remain on the ordinary path -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CompactPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build (cover wire view)
open GI.Vector.Affine (Principal)
open GI.LogSquared.Feedback

open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {k : ℕ}

variable {α : Type} {Γ : Formula.Context α}

open GI.Bound GI.LogSquared.Models GI.LogSquared.Coordinates.Native
open GI.Faithful.Ordinary GI.LogSquared.Wide.Focused Track
variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A C : Monomial) (a b : ℕ)

open GI.Quartic.OrdinaryRAM (AuxWire)
open GI.LogSquared.CoreRAM

variable (P : Projections (Top.policy A C) width) (f : Responses) (e : ℕ)
local notation "S" => networks main cov pol B r A C a b

def Three {β : Type} (d : β → ℕ) (R : β → Job.Link.Residual 0) (extra : β → Bits) : Prop :=
  let L := fun i => justAffine (d i) (policy (d i) (R i))
  RawPlay.Projected L extra 0 ∧ RawPlay.Linear L extra 0 ∧ RawPlay.Perfect L extra 0

theorem three {β : Type} {d : β → ℕ} {R : β → Job.Link.Residual 0} {extra : β → Bits}
    (h : Three d R extra) (D : Job.Link.Solver 0) : Job.Link.Programs d D R extra := by
  apply programs <;> rw [family]
  · exact h.1
  · exact h.2.1
  · exact h.2.2

def Concrete : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (y : β → Wire.Job), Job.Reads Δ y →
    ∀ h : ∀ t, Stair.Hard (y t).F (y t).hd (Top.policy A C),
    let N := fun t => netAt S (y t) (h t)
    ∃ (E : ∀ t, AuxWire (N t).X) (K : β → ℕ) (U : β → Stack.Rule)
      (rest : β → Bits) (R : β → Job.Link.Residual 0) (I : ∀ t, (N t).X.Job → Prop),
      Num Δ K ∧ Stack.Uniform Δ U ∧ Word Δ rest ∧ Three (fun t => (y t).d) R rest ∧
      (∀ t, Job.AlongExtra (N t) (h t) P f e (I t)) ∧
      (∀ t (z : (y t).OrdinaryAt depth), Job.Used (N t) (h t) P f e (.inl z) →
        FrameTable.Pointwise z.frame →
        Job.Link.Needed (N t) (h t) (E t) P f e z (I t)
          (continuation main cov pol B r A C a b (y t) (h t) z) (R t)) ∧
      (∀ t, Job.ExtraScripts (N t) (h t) (E t) P f e (U t) (K t))

end GI.LogSquared.Wide.Wire.CompactPlay
end
