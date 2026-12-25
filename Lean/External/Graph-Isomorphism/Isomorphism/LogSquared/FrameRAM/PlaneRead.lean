module

public import Isomorphism.LogSquared.FrameRAM.Plane

@[expose] public section

/-! # Finite field and prime vector operations used at an ordinary endpoint -/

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
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}

structure Read (Γ : Formula.Context α) (d : ∀ i, Plane (p i)) : Prop where
  base : Shown Γ (fun i => (d i).c)
  scalars : ScalarSpace Γ (fun i => (d i).b) (fun i => axes (d i).c)

theorem Read.pull (h : Read Γ d) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Read Δ (fun i => d (e i)) :=
  ⟨h.base.weaken inc,h.scalars.weaken inc⟩

attribute [local instance] Node.restrict Node.tower
def source (a : Node) : Plane a.p where
  F := a.F
  V := a.V
  e := a.B.e
  n := a.B.n*a.B.e
  b := a.B.field
  c := ExtensionRows.tower a.B.field a.B.space

theorem fromData {a : α → Node} (h : Data Γ a) :
    Read Γ (fun i => source (a i)) :=
  ⟨⟨h.field.prime,h.n.mul h.field.size⟩,h.scalar⟩
end Plane

end Node

end GI.LogSquared.FrameRAM
end
