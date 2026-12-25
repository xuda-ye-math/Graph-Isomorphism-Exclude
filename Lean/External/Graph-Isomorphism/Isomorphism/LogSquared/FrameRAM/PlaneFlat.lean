module

public import Isomorphism.LogSquared.FrameRAM.PlaneRead
public import Isomorphism.SingleExponential.Auxiliary.Basis.Maps

@[expose] public section

/-! # An explicitly spanned extension subspace and its inherited prime basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
variable {p : ℕ} [Fact p.Prime] (d : Plane p)

structure Flat (d : Plane p) where
  U : Submodule d.F d.V
  rows : List d.V
  spans : rowSpan (ZMod p) rows = U.restrictScalars (ZMod p)

namespace Flat
variable {d : Plane p} (u : d.Flat)

abbrev sub := u.U.restrictScalars (ZMod p)
abbrev basis := explicitBasis d.c u.sub u.rows u.spans

def inside : Plane p where
  F := d.F
  V := u.sub
  space := inferInstanceAs (Module d.F u.U)
  law := ⟨fun r s x => Subtype.ext (smul_assoc r s x.val)⟩
  e := d.e
  n := u.basis.1
  b := d.b
  c := u.basis.2

abbrev embed : u.inside.V →ₗ[ZMod p] d.V := u.sub.subtype

theorem injective : Function.Injective u.embed := u.sub.subtype_injective
theorem rank : u.inside.n = finrank (ZMod p) u.sub := u.inside.length.symm

end Flat
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}

structure Display (Γ : Formula.Context α) {d : ∀ i, Plane (p i)} (u : ∀ i, (d i).Flat) : Prop
    extends Read Γ d where
  rows : Word Γ (fun i => (d i).store (u i).rows)

variable {u : ∀ i, (d i).Flat} (h : Display Γ u)
include h

theorem Display.pull {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Display Δ (d := fun i => d (e i)) (fun i => u (e i)) :=
  ⟨h.toRead.pull inc,h.rows.weaken inc⟩

theorem Display.embed : BasisRAM.Map Γ (fun i => (u i).inside.c)
    (fun i => (d i).c) (fun i => (u i).embed) :=
  h.base.embedded (fun i => (u i).sub) _ (fun i => (u i).spans) h.rows
end Plane

end Node

end GI.LogSquared.FrameRAM
end
