module

public import Isomorphism.LogSquared.FrameRAM.PlaneWindow
public import Isomorphism.LogSquared.FrameRAM.PlaneInner

@[expose] public section

/-! # Transport generators through the two constraints -/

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
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.FiniteAlgebra.Dispatch
open Summand.Assembly.Primary
variable {p : ℕ} [Fact p.Prime] {d : Plane p} (x u : d.Flat)

def Flat.join : d.Flat where
  U := x.U ⊔ u.U
  rows := x.rows ++ u.rows
  spans := by rw [rowSpan_append,x.spans,u.spans,Submodule.restrictScalars_sup]

open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.FiniteAlgebra.Dispatch GI.Service
open Summand.Assembly.Primary.Operators
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable {u v : ∀ i, (d i).Flat} (h : Display Γ u)
include h

theorem Display.join (k : Display Γ v) :
    Display Γ (d := d) (fun i => (u i).join (v i)) :=
  ⟨h.toRead,Elimination.append_rows h.rows k.rows⟩

theorem Display.candidates (k : Display Γ v) :
    Word Γ (fun i => BasisRAM.matrix (d i).opRows ((u i).candidates (v i))) :=
  (h.toRead.inclusion.thenMap (constraintMap h.base _ _ h.rows k.rows)).fiber
    (fun _ => []) (Word.const _ (Codec.nat.list.list.put []))
end Plane

end Node

end GI.LogSquared.FrameRAM
end
