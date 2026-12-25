module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupRead
public import Isomorphism.LogSquared.FrameRAM.CascadeDualResponse

@[expose] public section

/-! # The charged group answer has a single budget shared by all adaptive branches -/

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

namespace Session
variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {A B : ∀ i, Set (s i).G} {m n : α → ℕ}

structure Bill (Γ : Formula.Context α) (s : α → Session) (m : α → ℕ) (A : ∀ i, Set (s i).G) : Prop where
  run : ∀ {c : α → Control} {w N U : α → ℕ}, Num Γ N →
    (∀ i, Board.Warrant (s i).q (c i) (w i) (N i) (U i)) →
    (∀ i, m i ≤ U i) → ∀ f : α → Policy,
      Response Γ c w f m (fun i => (s i).old) A

theorem Bill.widen (h : Bill Γ s m A) (e : ∀ i, m i ≤ n i) : Bill Γ s n A := by
  constructor
  intro c w N U k a l f
  exact Paid.widen (h.run k a (fun i => (e i).trans (l i)) f) e

theorem Bill.change (h : Bill Γ s m A) (e : ∀ i, A i = B i) : Bill Γ s m B := by
  rw [← funext e]
  exact h

theorem Bill.free (z : ∀ i, Option (GeneratorCoset (s i).G))
    (hz : Word Γ (fun i => Solvable.reply (s i).old (z i))) (he : ∀ i, answers (z i) = A i) :
    Bill Γ s m A := by
  constructor
  intro c w N U _ _ _ f
  exact Response.free z hz he

theorem Bill.split {P : α → Prop} [DecidablePred P] (hp : Num Γ (fun i => bit (P i)))
    (yes : Bill (Γ.reindex (@Subtype.val α P)) (fun i => s i.val)
      (fun i => m i.val) (fun i => A i.val))
    (no : Bill (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (fun i => s i.val)
      (fun i => m i.val) (fun i => A i.val)) :
    Bill Γ s m A := by
  constructor
  intro c w N U k a l f
  apply Paid.split hp
  · let e := @Subtype.val α P
    exact yes.run (c := c ∘ e) (w := w ∘ e) (U := U ∘ e) (k.reindex e)
      (fun i => a (e i)) (fun i => l (e i)) (f ∘ e)
  let e := @Subtype.val α (fun i => ¬P i)
  exact no.run (c := c ∘ e) (w := w ∘ e) (U := U ∘ e) (k.reindex e)
    (fun i => a (e i)) (fun i => l (e i)) (f ∘ e)

end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
