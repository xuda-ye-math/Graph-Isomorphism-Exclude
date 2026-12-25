module

public import Isomorphism.LogSquared.FrameRAM.PlaneInner
public import Isomorphism.SingleExponential.Auxiliary.Basis.FactorSpace

@[expose] public section

/-! # A linear quotient with computable representatives and inherited scalars -/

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
namespace Flat
variable {p : ℕ} [Fact p.Prime] {d : Plane p} (u v : d.Flat)

abbrev rep := FactorSpace.sectionMap d.c u.rows u.spans
def up : Plane p := by
  let _ : Module d.F (d.V ⧸ u.sub) := inferInstanceAs (Module d.F (d.V ⧸ u.U))
  exact {
    F := d.F
    V := d.V ⧸ u.sub
    law := ⟨by
      intro a b x
      obtain ⟨z,rfl⟩ := u.sub.mkQ_surjective x
      exact congrArg u.sub.mkQ (smul_assoc a b z)⟩
    e := d.e
    n := (GI.Auxiliary.Radical.Space.basis d.c u.rows u.spans).1
    b := d.b
    c := FactorSpace.basis d.c u.rows u.spans }

theorem sectionRight (x : u.up.V) : u.sub.mkQ (u.rep x) = x :=
  GI.Auxiliary.Radical.Space.right d.c u.rows u.spans x

def image : u.up.Flat where
  U := (show Submodule d.F (d.V ⧸ u.U) from v.U.map u.U.mkQ)
  rows := v.rows.map u.sub.mkQ
  spans := by
    have he := row_span_map v.rows u.sub.mkQ
    rw [v.spans] at he
    exact he

end Flat
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable {u v : ∀ i, (d i).Flat} (h : Display Γ u)
include h

theorem Display.projection : BasisRAM.Map Γ (fun i => (d i).c) (fun i => (u i).up.c)
    (fun i => (u i).sub.mkQ) :=
  FactorSpace.projection h.base _ (fun i => (u i).spans) h.rows

theorem Display.represent : BasisRAM.Map Γ (fun i => (u i).up.c) (fun i => (d i).c)
    (fun i => (u i).rep) :=
  FactorSpace.embedding h.base _ (fun i => (u i).spans) h.rows
end Plane

end Node

end GI.LogSquared.FrameRAM
end
