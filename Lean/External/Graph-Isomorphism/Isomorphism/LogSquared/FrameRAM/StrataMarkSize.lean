module

public import Isomorphism.LogSquared.FrameRAM.StrataMarks

@[expose] public section

/-! # The natural letter tests have polynomial display size -/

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
open Local Local.Tape GI.RAM.ShortRead GI.LogSquared.Positions
open GI.RAM.Auxiliary.SingleExponential.Double
open scoped _root_.Classical
namespace Numbered

variable (v : Node) (a : RegularOrder v.v.P.T v.Y) (b : Letters (node v a) a.sites)

structure FitsMarks (N : ℕ) : Prop where
  count : a.sites.rows.length ≤ N
  labels : ∀ i, (a.labels i).rows.length ≤ N
  vectors : ∀ i, (b.vec i).rows.length ≤ N
  forms : ∀ i, (b.dual i).rows.length ≤ N

theorem marks_size {N : ℕ} (h : 2 ≤ N) (s : FitsMarks v a b N) :
    (marks v a b).length ≤ N^18 := by
  have narrow {x : ℕ} (e : x ≤ N) : (ones x).length ≤ N^1 := by simpa
  have tiny (p : Prop) : bit p ≤ N := by unfold bit; split <;> omega
  apply Tape.length _ _ h (by simpa using s.count : a.sites.rows.length ≤ N^1)
    (k := 14)
  intro j
  have one := (Roster.position (a.labels j) 1).isLt.le.trans (s.labels j)
  unfold line
  exact Size.joined h (Size.joined h (narrow one) (narrow (s.labels j)))
    (Size.joined h (Size.joined h (narrow (s.vectors j)) (narrow (s.forms j)))
      (Size.joined h
        (size_grid _ _ _ h (s.vectors j) (s.labels j) fun _ _ => tiny _)
        (size_grid _ _ _ h (s.forms j) (s.labels j) fun _ _ => tiny _)))
end Numbered

end Node

end GI.LogSquared.FrameRAM
end
