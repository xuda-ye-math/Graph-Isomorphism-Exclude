module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutTransitRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutWarrant
public import Isomorphism.LogSquared.FrameRAM.CascadeDualResponse

@[expose] public section

/-! # Submitting a positive-dimensional scalar comparison at its actual cost -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.FiniteAlgebra.Dispatch
namespace Transit
variable {α : Type} {Γ : Formula.Context α} {t : α → Transit}
variable (r : Junction.Read Γ (fun i => (t i).a)) (d : Data Γ (fun i => (t i).before))
include r d
variable {c : α → Control} {w N U : α → ℕ}

theorem pay (hn : Num Γ N) (f : α → Policy)
    (allow : ∀ i, Board.Warrant (t i).q (c i) (w i) (N i) (U i))
    (pos : ∀ i, 0 < (t i).m) (bound : ∀ i, (t i).m ≤ U i)
    (sq : ∀ i, (t i).bases.m ≤ (t i).m^2)
    (thin : ∀ i, (t i).before.Thin)
    (faith : ∀ i, Function.Injective (t i).before.coeffMap) :
    Response Γ c w f (fun i => (t i).m) (fun i => (t i).old)
      (fun i => (t i).before.solutions) := by
  have he := dimension d
  have hN : Num Γ (fun i => max (N i) (t i).m) :=
    (hn.iteLe he he hn).congr fun _ => Nat.max_def.symm
  let s := fun i => (t i).q.sized (t i).target (t i).book
    ((allow i).base.trans (le_max_left _ (t i).m)) (pos i) (le_max_right _ _) (sq i)
  have p := r.board.toRead.paid (fun i => (t i).target) (fun i => (t i).book) s
    (fun i => (c i).x.k-1) hN (packet r d faith) c w f (fun i => (allow i).r)
    (fun i => (allow i).W) (fun i => Nat.sub_add_cancel (allow i).k)
    (fun i => (allow i).u) (fun i => (allow i).width)
    (fun i => (allow i).permits _ _ (s i) (bound i) (thin i))
  apply p.after
  intro z
  let a := fun i => (z i).answer
  let Δ := Γ.adjoin (fun i => (t i).child.output (a i))
  have inc : Inclusion Γ Δ id := ⟨some,fun _ _ => rfl⟩
  refine ⟨fun i => ⟨(t i).channel.back (a i),(t i).restore _ (z i).sound⟩,?_⟩
  exact ((line r d).pull inc).restore a (Word.input Δ none)

end Transit
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
