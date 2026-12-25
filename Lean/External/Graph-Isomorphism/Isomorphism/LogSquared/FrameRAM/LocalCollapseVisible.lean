module

public import Isomorphism.LogSquared.FrameRAM.LocalCollapse

@[expose] public section

/-! # Computing the least source row of each image -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
namespace Collapse
variable {X Y : α → Type} {c : ∀ i, Collapse (X i) (Y i)}
structure Visible (Γ : Formula.Context α) {X Y : α → Type}
    (c : ∀ i, Collapse (X i) (Y i)) : Prop where
  count : Num Γ (fun i => (c i).before.rows.length)
  equal : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y : ∀ i, X (e i),
    Num Δ (fun i => Roster.rank (c (e i)).before (x i)) →
    Num Δ (fun i => Roster.rank (c (e i)).before (y i)) →
    Num Δ (fun i => bit ((c (e i)).send (x i) = (c (e i)).send (y i)))

namespace Visible
variable (d : Visible Γ c)
include d

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Visible Δ (fun i => c (e i)) := by
  refine ⟨d.count.weaken inc,?_⟩
  intro γ Ξ k h
  exact d.equal (Loaded.extend inc h)

theorem lift (n : α → ℕ) :
    Visible (Γ.bindFin n) (fun z => c z.1) :=
  d.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem locate (x : ∀ i, X i) (hx : Num Γ (fun i => Roster.rank (c i).before (x i))) :
    Num Γ (fun i => Roster.rank (c i).before ((c i).rep ((c i).send (x i)))) := by
  let n := fun i => (c i).before.rows.length
  let t := fun (i : α) (j : Fin (n i)) =>
    (c i).send (x i) = (c i).send ((c i).before.rows.get j)
  have e := d.equal (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => x z.1) (fun z => (c z.1).before.rows.get z.2)
    (hx.liftFin n) (numbered _)
  refine firstFin (p := t) d.count e
    (fun i => Roster.position (c i).before ((c i).rep ((c i).send (x i)))) ?_ ?_
  · intro i
    unfold t
    rw [Roster.retrieve,right]
  · intro i j lt p
    have r := (c i).first ((c i).before.rows.get j)
    unfold t at p
    rw [← p,Roster.rank_at] at r
    exact lt.not_ge r
end Visible
end Collapse
end Local

end Node

end GI.LogSquared.FrameRAM
end
