module

public import Isomorphism.LogSquared.CoordinateRAM.PointBoard

@[expose] public section

/-! # Compile the ordered generator list by testing raw point relations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

structure Tests (Γ : Formula.Context α) (x : α → PointBoard) : Prop where
  count : Num Γ (fun i => (x i).points.length)
  equal : PointTape.raw Γ (fun i => (x i).points)
  motion : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (x (e i)).s.length, Num Δ (fun i => (j i).val) →
      PointTape.links Δ (fun i => (x (e i)).points)
        (fun i => (x (e i)).turn ((x (e i)).s.get (j i)))

namespace Tests

variable (h : Tests Γ x)
include h

theorem sheet : PointTape.sheet Γ (fun i => (x i).points) :=
  PointTape.keys (l := fun i => (x i).points) h.count h.equal

theorem degree : Num Γ (fun i => (x i).degree) :=
  Archive.Visible.count (l := fun i => (x i).points.dedup)
    (f := fun i => PointTape.key (x i).points) h.sheet

theorem column {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (j : ∀ i, Fin (x (e i)).s.length) (hj : Num Δ (fun i => (j i).val)) :
    Scan.Table Δ (fun i => (x (e i)).perm ((x (e i)).s.get (j i))) := by
  let n := fun i => (x (e i)).degree
  let k := fun z : Σ i, Fin (n i) => n z.1
  have a : PointTape.sheet Δ (fun i => (x (e i)).points) :=
    Archive.Visible.pull (l := fun i => (x i).points.dedup)
      (f := fun i => PointTape.key (x i).points) h.sheet e inc.port inc.value
  apply PointTape.turn (l := fun i => (x (e i)).points) a
    (fun i => (x (e i)).turn ((x (e i)).s.get (j i))) _ (fun i => (x (e i)).inverse _)
  exact h.motion (Δ := (Δ.bindFin n).bindFin k) (e := fun z => e z.1.1)
    ⟨fun t => some (some (inc.port t)),fun t z => inc.value t z.1.1⟩
    (fun z => j z.1.1) ((hj.liftFin n).liftFin k)

theorem moves (hs : Num Γ (fun i => (x i).s.length)) :
    PermList Γ (fun i => (x i).moves) :=
  Atom.Probe.mapTables (l := fun i => (x i).s) (fun i => (x i).perm) hs
    (h.column (Δ := Γ.bindFin fun i => (x i).s.length) (e := Sigma.fst)
      ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ _))

end Tests
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
