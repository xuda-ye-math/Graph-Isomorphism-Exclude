module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupShort
public import Isomorphism.LogSquared.FrameRAM.CascadeDualLoop

@[expose] public section

/-! # Pay for the realized sequence of subgroup refinements and bound every intermediate reply -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open Blocks.Sections
namespace Session
variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {N : α → ℕ}
    (k : Read Γ s) (hn : Num Γ N) (A : ∀ i, ℕ → Set (s i).G)
    (m : ∀ i, Fin (N i) → ℕ) (init : ∀ i, A i 0 = Set.univ)
include k hn init

theorem Read.loop
    (next : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (N (e i)), Num Δ (fun i => (j i).val) →
        Bill Δ (s ∘ e) (fun _ => 0) (fun i => A (e i) (j i).val) →
        Bill Δ (s ∘ e) (fun i => m (e i) (j i)) (fun i => A (e i) ((j i).val+1))) :
    Bill Γ s (fun i => ((List.finRange (N i)).map (m i)).sum) (fun i => A i (N i)) := by
  let put := fun i j (r : Stack.Reply (A i j)) => Solvable.reply (s i).old r.answer
  let start := fun i => (s i).initial (init i)
  have first : Word Γ (fun i => put i 0 (start i)) :=
    (Word.bit _ true).append (Word.append k.seeds
      (Node.Summand.Assembly.neutralImage (fun i => (s i).old) k.degree))
  constructor
  intro c w L U hl access bound f
  have run : Paid Γ c w f (fun i => ((List.finRange (N i)).map (m i)).sum)
      (fun i => put i (N i)) := by
    apply Paid.loop put start hn first (capacity_num k.degree (k.degree.mul k.degree))
      (fun i _ r => BoundedPass.space (s i).old (s i).faithful r)
    intro β Δ e inc j q hj hq
    have b := next inc j hj (Bill.free (fun i => (q i).answer) hq (fun i => (q i).sound))
    apply short (k.pull inc)
    apply b.run (c := c ∘ e) (w := w ∘ e) (U := U ∘ e) (hl.weaken inc)
      (fun i => access (e i))
    intro i
    exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (List.mem_finRange (j i)))).trans (bound (e i))
  obtain ⟨l,y,b,r⟩ := run
  exact ⟨l,fun i => ⟨(y i).answer,(y i).sound⟩,b,r⟩
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
