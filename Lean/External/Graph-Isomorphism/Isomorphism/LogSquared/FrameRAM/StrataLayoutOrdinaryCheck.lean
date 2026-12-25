module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryRank

@[expose] public section

/-! # A machine test separates the two trivial rank cases before any paid request -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}

theorem Read.check {m : α → ℕ} (h : Read Γ d)
    (go : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      (∀ i, (d (e i)).Live) →
      Session.Bill Δ (s ∘ e) (m ∘ e) (fun i => (d (e i)).hit)) :
    Session.Bill Γ s m (fun i => (d i).hit) := by
  let P := fun i => (d i).rank = (d i).other
  apply Session.Bill.split h.same
  · let e := @Subtype.val α P
    have k : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    let Q := fun i => (d (e i)).rank = 0
    apply Session.Bill.split (bit_isZero (h.pull k).left.rank)
    · let j := @Subtype.val _ Q
      exact ((h.pull k).src.pull (e := j) (Δ := (Γ.reindex e).reindex j)
        ⟨id,fun _ _ => rfl⟩).whole (fun i => (d (e (j i))).zero i.property
          (i.val.property.symm.trans i.property))
    let j := @Subtype.val _ (fun i => ¬Q i)
    exact go (e := e ∘ j) (Δ := (Γ.reindex e).reindex j) ⟨id,fun _ _ => rfl⟩
      (fun i => ⟨Nat.pos_of_ne_zero i.property,i.val.property⟩)
  exact Session.Bill.empty (fun i => (d i.val).different i.property)

def Positive : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → Session} {t : ∀ i, Ordinary (u i)},
    Read Δ t → (∀ i, (t i).Live) →
      Session.Bill Δ u (fun i => (t i).price) (fun i => (t i).hit)

theorem service (solve : Positive) : Service := by
  intro β Δ u t h
  apply h.check
  intro γ Ω e inc live
  exact solve (h.pull inc) live
end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
