module

public import Isomorphism.LogSquared.FrameRAM.OrderedGroup
public import Isomorphism.LogSquared.FrameRAM.AlignLift

@[expose] public section

/-! # Apply the corrected inverse of the selected row representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}

variable {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}

variable {ys : ∀ i, List (b i).node.Y} {m : ∀ i, (b i).node.Meets}

abbrev Hit.destination {s : Sheet} (q : s.Hit) (r : s.group) : s.U :=
  (s.lifts.lift r⁻¹).val.unop q.success.inside

theorem Read.applyLift (h : Read Γ b)
    (entry : Entry Γ (fun i => (b i).node) l)
    (points : PointsRead Γ (fun i => (b i).node) ys)
    (mask : Mask Γ (fun i => (b i).node) l (fun i => (b i).B))
    (g : ∀ i, (b i).group) (hg : Scan.Table Γ (fun i => (b i).repr (g i)))
    (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).node.put (v i).val)) :
    Word Γ (fun i => (b i).node.put (((b i).lifts.lift (g i)).val.unop (v i)).val) := by
  have u := h.lift entry points mask g hg
  have z := h.data.move (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩
    (fun i => (g i).val) (fun i => (v i).val) hg hv
  apply (h.data.actValue (fun i => ((b i).lifts.coeff (g i)).val)
    (fun i => (b i).node.operator (g i).val (v i).val) u z).congr
  intro i
  simp only [(b i).lifts.lift_apply]
  rfl

theorem Ordered.destination (h : Ordered Γ D w x t)
    (entry : Entry Γ (fun i => (b i).node) l)
    (points : PointsRead Γ (fun i => (b i).node) ys)
    (mask : Mask Γ (fun i => (b i).node) l (fun i => (b i).B)) :
    Word Γ (fun i => (b i).node.put ((w i).destination (t i)).val) := by
  have r : Scan.Table Γ (fun i => (b i).repr (t i)⁻¹) :=
    Word.congr (h.tail.inv h.data.degree) fun i => by simp only [map_inv]
  exact h.toRead.applyLift entry points mask _ r (fun i => (w i).success.inside)
    (h.toRead.target w)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
