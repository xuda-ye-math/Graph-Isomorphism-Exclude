module

public import Isomorphism.LogSquared.RawRAM.Top
public import GIReduce.Bound.LogSquared.Equations.Top

@[expose] public section

/-! # The question remaining after both affine tests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide
variable {ι : Type} {B : ι → Pass.Policy}

variable {extra : ι → Bits} {k : ℕ}

structure Pending (B : ι → Pass.Policy) (k : ℕ) extends Call B where
  large : ¬ toCall.fits k
  z : toCall.Shape
  wide : toCall.WideOrbit
  shown : toCall.screen.out = .inr (z,⟨wide⟩)

namespace Pending

variable (p : Pending B k)

def request := Equations.request p.job (k := k) ⟨p.large,p.wide⟩ p.z
abbrev through (h : p.only) := p.request.through p.v.x.ht h

theorem exact_shape : p.request.shape = p.z := by
  unfold request Equations.request
  cases p.z <;> rfl

theorem large_top (h : p.only) : p.cap < 2 ^ p.v.x.F.topLog :=
  p.request.large_top p.v.x.ht h

end Pending

structure Read (Γ : Formula.Context α) (p : α → Pending B k) (extra : ι → Bits) : Prop where
  data : Visible Γ (fun i => (p i).toCall) extra
  shape : Word Γ (fun i => (p i).shape (p i).z)

theorem Read.reindex {p : α → Pending B k} (h : Read Γ p extra) {β : Type} (g : β → α) :
    Read (Γ.reindex g) (fun i => p (g i)) extra :=
  ⟨h.data.reindex g,h.shape.reindex g⟩

end GI.LogSquared.Feedback.RawPlay
end
