module

public import Isomorphism.LogSquared.FrameRAM.MatrixRadical

@[expose] public section

/-! # Read the complete radical from the original seeds and the frame tests -/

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
open GI.LogSquared.Positions GI.RAM.ShortRead
namespace MatrixImage
open GI.LogSquared.CoreRAM

variable {a : α → Node} {l : ∀ i, List (a i).v.P.I}
    {b : ∀ i, (a i).Book (l i)} {n : α → ℕ}

theorem numbered (h : Data Γ a) :
    PermList Γ (fun i => (a i).seeds.map (view (a i)).act) := by
  apply Word.congr h.seeds
  intro i
  exact congrArg (fun w : (a i).H →* Perm (a i).degree =>
    (Codec.permutation _).list.put ((a i).seeds.map w)) (Pullback.numbered_act _ _).symm

theorem program (main : CFSG) (h : Book.Read Γ b) (z : Data Γ a)
    (hpos : ∀ i, 0 < (a i).z.r) (hn : Num Γ n)
    (bound : ∀ i, 2^((a i).z.r^2) ≤ n i) :
    PermList Γ (fun i => (generators (a i)).map (a i).act) := by
  let _ := Clock.short main
  have out := GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.computes
    (fun i => view (a i)) (fun i => (projection (a i)).range)
    (fun i => quotient (a i)) (fun i => (projection (a i)).rangeRestrict_surjective)
    (fun i => parameter (a i)) (fun i => gamma (a i)) (fun i => (a i).seeds)
    (fun i => (a i).seed_top) (fun i => test (a i)) (fun i => test_iff (a i))
    z.degree (param h) (scale h hpos hn bound) (fun _ => Nat.le_add_left _ _)
    (numbered z) (visible h)
  apply Word.congr out
  intro i
  exact congrArg (fun w : (a i).H →* Perm (a i).degree =>
    (Codec.permutation _).list.put ((generators (a i)).map w)) (Pullback.numbered_act _ _)

end MatrixImage

end Node

end GI.LogSquared.FrameRAM
end
