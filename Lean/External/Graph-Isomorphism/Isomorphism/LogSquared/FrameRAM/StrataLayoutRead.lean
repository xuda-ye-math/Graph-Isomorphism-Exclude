module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutCharge
public import Isomorphism.LogSquared.FrameRAM.LocalTranslate

@[expose] public section

/-! # The tables needed to enter a new product representation -/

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

variable {α : Type} {Γ : Formula.Context α} {p r : α → ℕ}

structure Front.Read (Γ : Formula.Context α) {p r : α → ℕ}
    (a : ∀ i, Front (p i) (r i)) : Prop where
  count : Num Γ (fun i => (a i).sites.rows.length)
  access : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (a (e i)).I, Num Δ (fun i => Roster.rank (a (e i)).sites (j i)) →
      Seen Δ (fun i => (a (e i)).inherited (j i))
  names : Letters.Lengths Γ (fun i => (a i).sites) (fun i => (a i).names)
  tests : Letters.Lengths Γ (fun i => (a i).sites) (fun i => (a i).tests)
  vector : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (a (e i)).I, Num Δ (fun i => Roster.rank (a (e i)).sites (j i)) →
    ∀ x : ∀ i, ((a (e i)).b (j i)).tag.pair.space,
    Num Δ (fun i => Roster.rank ((a (e i)).names (j i)) (x i)) →
    ∀ g : ∀ i, (a (e i)).A (j i), Num Δ (fun i => Roster.rank ((a (e i)).labels (j i)) (g i)) →
    Num Δ (fun i => bit (Numbered.testVector (a (e i)).localAction (j i) (g i) (x i)))
  form : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (a (e i)).I, Num Δ (fun i => Roster.rank (a (e i)).sites (j i)) →
    ∀ x : ∀ i, Module.Dual ((a (e i)).b (j i)).tag.pair.model.field
        ((a (e i)).b (j i)).tag.pair.space,
    Num Δ (fun i => Roster.rank ((a (e i)).tests (j i)) (x i)) →
    ∀ g : ∀ i, (a (e i)).A (j i), Num Δ (fun i => Roster.rank ((a (e i)).labels (j i)) (g i)) →
    Num Δ (fun i => bit (Numbered.testForm (a (e i)).localAction (j i) (g i) (x i)))

structure Rear.Read (Γ : Formula.Context α) {p r : α → ℕ}
    (s : ∀ i, Rear (p i) (r i)) : Prop where
  count : Num Γ (fun i => (s i).sites.rows.length)
  access : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (s (e i)).J, Num Δ (fun i => Roster.rank (s (e i)).sites (j i)) →
      Seen Δ (fun i => (s (e i)).atSite (j i))

structure Board.Read (Γ : Formula.Context α) (q : α → Board) : Prop where
  prime : Num Γ (fun i => (q i).p)
  fund : Allowance Γ (fun i => (q i).r) (fun i => (q i).W)
  cap : ∀ i, (q i).u ≤ (q i).r * (q i).W
  front : Front.Read Γ (fun i => (q i).d)
  back : Rear.Read Γ (fun i => (q i).s)

end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
