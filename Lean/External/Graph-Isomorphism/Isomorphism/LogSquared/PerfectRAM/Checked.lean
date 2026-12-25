module

public import Isomorphism.LogSquared.PerfectRAM.Quotient
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Matrix
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Packet

@[expose] public section

/-! # The checked top table from a packed matrix of original answers -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open Layers
namespace Source
variable (u : Source)
abbrev Grid := u.task.OrbitGrid u.s.x.F u.w
abbrev valid (v : u.Grid) := u.task.orbitValid u.s.x.F u.w u.s.x.ht v = true
abbrev checked (v : u.Grid) (h : u.valid v) := u.task.orbitChecked u.s.x.F u.w u.s.x.ht v h
abbrev packed (v : u.Grid) := Batch.packed (fun a : u.Orbit => Batch.packed
  (fun b : u.Orbit => Solvable.reply (Jobs.cover u.N) (v a b)))
end Source

namespace Fields
variable {u : α → Source} (h : Fields Γ u) (v : ∀ i, (u i).Grid)
    (M : Word Γ (fun i => (u i).packed (v i)))
include h M

theorem grid_cell (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => Solvable.reply (Jobs.cover (u i).N) (v i (a i) (b i))) :=
  Perfect.matrix_cell (fun i => Jobs.cover (u i).N) v h.seed.degree h.count
    (M.congr (fun i => Perfect.matrix_packed _ (v i))) a b ha hb

theorem checked_packet (hf : ∀ i, (u i).valid (v i)) :
    Word Γ (fun i => (((u i).checked (v i) (hf i)).packet (u i).projected).encode) := by
  let x := fun i => (u i).checked (v i) (hf i)
  have shown : Word Γ (fun i => (TablePacket.display (u i).projected.action
      (u i).projected.gens (x i)).encode) := by
    refine TablePacket.assemble (fun i => (u i).projected.action)
      (fun i => (u i).projected.gens) x h.basic.degree h.count h.top_gens h.outer_map ?_
    intro β Δ e r he a b ha hb
    dsimp only [x,Source.checked,Elementary.Task.orbitChecked,Linked.checked] at a b ha hb ⊢
    have k := h.pull (Δ := Δ) e r he
    exact k.projection (fun i => v (e i) (a i) (b i))
      (k.grid_cell (fun i => v (e i)) (M.pull e r he) a b ha hb)
  exact shown.congr (fun _ => rfl)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
end
