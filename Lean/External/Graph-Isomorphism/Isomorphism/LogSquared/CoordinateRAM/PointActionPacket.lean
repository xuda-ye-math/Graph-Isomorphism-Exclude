module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOperator

@[expose] public section

/-! # Separate the ambient evaluation contract from the work and schedule records -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan GI.FiniteAlgebra.ExtensionRows
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))

variable (l : ∀ i, Reached (d i)) (g : ∀ i, (l i).Batch)

structure Packet where
  board : PointBoard
  V : Type
  encode : V → Bits
  act : Tape.Element board → V → V

def Packet.reads (t : α → Packet) (Γ : Formula.Context α) : Prop :=
  ∀ g : ∀ i, Tape.Element (t i).board,
    AmbientView Γ (fun i => (t i).board) g →
  ∀ v : ∀ i, (t i).V, Word Γ (fun i => (t i).encode (v i)) →
    Word Γ (fun i => (t i).encode ((t i).act (g i) (v i)))

def Setup.packet {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {u : Stored d} {w : ProductWork u} (o : Setup w) : Packet :=
  let _ := o.prime
  let _ := o.algebra
  ⟨a,u.V,JobTape.restrictedRow o.field o.basis,fun g v => u.model.model.act g v⟩

theorem fromPacket (t : CoverTests Γ x)
    (op : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Packet.reads (fun i => (s (e i)).packet) Δ) :
    Acts s Γ := by
  intro β Δ e inc z hz v hv
  exact op inc (fun i => (x (e i)).D.projection (z i)) ((t.pull inc).projectedView z hz) v hv

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
