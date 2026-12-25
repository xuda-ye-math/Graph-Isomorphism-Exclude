module

public import Isomorphism.LogSquared.FrameRAM.MatrixSocle

@[expose] public section

/-! # Compute the radical-free socle preimage at the same squared-log allowance -/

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
open GI.LogSquared.CoreRAM GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible

variable {a : α → Node} {l : ∀ i, List (a i).v.P.I} {b : ∀ i, (a i).Book (l i)}
    {n : α → ℕ} (main : CFSG) (h : Book.Read Γ b) (z : Data Γ a)
    (hpos : ∀ i, 0 < (a i).z.r) (hn : Num Γ n) (bound : ∀ i, 2^((a i).z.r^2) ≤ n i)
    (hs : ∀ i, Group.IsSolvable (a i).passiveImage) (gap : ∀ i, (a i).StrictInput)

include h z hpos hn bound

theorem prepared : @Socle.Input _ (Clock.short main) α Γ
    (fun i => problem (a i) (hs i) (gap i)) := by
  let _ := Clock.short main
  refine ⟨z.degree,param h,scale h hpos hn bound,fun _ => Nat.le_add_left _ _,numbered z,?_⟩
  apply Word.congr (program main h z hpos hn bound)
  intro i
  exact congrArg (fun w : (a i).H →* Perm (a i).degree =>
    (Codec.permutation _).list.put ((generators (a i)).map w)) (Pullback.numbered_act (a i).act (a i).faithful).symm

include main in
theorem preimage :
    PermList Γ (fun i => (rows (a i) (hs i) (gap i)).map (a i).act) := by
  let _ := Clock.short main
  apply Word.congr (prepared main h z hpos hn bound hs gap).prepare
  intro i
  exact congrArg (fun w : (a i).H →* Perm (a i).degree =>
    (Codec.permutation _).list.put ((rows (a i) (hs i) (gap i)).map w))
    (Pullback.numbered_act (a i).act (a i).faithful)

end MatrixImage

end Node

end GI.LogSquared.FrameRAM
end
