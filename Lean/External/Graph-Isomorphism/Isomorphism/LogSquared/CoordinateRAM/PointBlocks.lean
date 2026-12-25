module

public import Isomorphism.LogSquared.CoordinateRAM.PointJobs

@[expose] public section

/-! # Recover a block index from its underlying active slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


open GI.RAM.Quartic GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Quartic.OrbitScan

namespace Blocks
variable {z : α → Input} (h : Blocks Γ z)


abbrev under (u : Input) := u.R.underlying u.c u.main u.O

theorem order (u : Input) : Listing u.rawBlocks :=
  ⟨blocks_unique _ _ _ _,u.R.listed _ _ _⟩

theorem find_image {X Y : Type} [DecidableEq Y] (f : X ↪ Y) (l : List X) (x : X)
    (hx : x ∈ l) : (l.find? (fun k => decide (f k = f x))) = some x := by
  cases e : l.find? (fun k => decide (f k = f x)) with
  | none => exact (List.find?_eq_none.mp e x hx (by simp)).elim
  | some y =>
    have t := List.find?_some e
    exact congrArg some (f.injective (of_decide_eq_true t))

include h

theorem length : Num Γ (fun i => (z i).rawBlocks.length) :=
  Archive.Visible.count (l := fun i => (z i).rawBlocks) (f := fun i => (z i).start) h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Blocks Δ (fun i => z (e i)) :=
  Archive.Visible.pull (l := fun i => (z i).rawBlocks) (f := fun i => (z i).start)
    h e inc.port inc.value

theorem slot (x : ∀ i, (z i).R.Blocks (z i).c (z i).main (z i).O)
    (hx : Spectral.At Γ (fun i => (z i).rawBlocks) x) :
    Spectral.At Γ (fun i => (z i).slots) (fun i => under (z i) (x i)) := by
  obtain ⟨j,hj,ej⟩ := hx
  have w := Archive.Visible.get (l := fun i => (z i).rawBlocks)
    (f := fun i => (z i).start) h j hj
  refine ⟨fun i => activeId (C := (z i).C) (under (z i) (x i)),?_,fun _ => get_activeId _⟩
  apply w.headField.congr
  intro i
  rw [ej i]
  exact field_zero _ _

theorem locate (x : ∀ i, (z i).R.Blocks (z i).c (z i).main (z i).O)
    (hx : Spectral.At Γ (fun i => (z i).slots) (fun i => under (z i) (x i))) :
    Spectral.At Γ (fun i => (z i).rawBlocks) x := by
  let n := fun i => (z i).rawBlocks.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := (h.pull inc).slot (fun j => (z j.1).rawBlocks.get j.2)
    ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩
  refine find_some (l := fun i => (z i).rawBlocks)
    (q := fun i b => decide (under (z i) b = under (z i) (x i))) h.length ?_
    (fun i => find_image (under (z i)) _ _ ((order (z i)).full (x i)))
  apply (same (fun j => (z j.1).C.activeRows_spec) t (hx.liftFin n)).congr
  intro j
  simp only [decide_eq_true_eq]

end Blocks
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
