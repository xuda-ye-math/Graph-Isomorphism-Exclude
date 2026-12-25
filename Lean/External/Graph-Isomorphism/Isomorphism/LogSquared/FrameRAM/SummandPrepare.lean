module

public import Isomorphism.LogSquared.FrameRAM.SummandLayer

@[expose] public section

/-! # Expose the ordered simple factors without a decomposition oracle -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.RadicalFree
namespace Layer
variable {a : α → Node} {l : ∀ i, List (a i).v.P.I} {b : ∀ i, (a i).Book (l i)}
    {n : α → ℕ} (main : CFSG) (h : Book.Read Γ b) (z : Data Γ a)
    (hpos : ∀ i, 0 < (a i).z.r) (hn : Num Γ n) (bound : ∀ i, 2^((a i).z.r^2) ≤ n i)
    (hs : ∀ i, Group.IsSolvable (a i).passiveImage) (gap : ∀ i, (a i).StrictInput)
    (P : ∀ i, ∀ M : minima (MatrixImage.residual (a i)), Power M)
    [∀ i, Fintype (minima (MatrixImage.residual (a i)))]

include h z hpos hn bound in
theorem ready : Inputs Γ main (fun i => plan (a i) (hs i) (gap i) (P i)) := by
  let _ := Clock.short main
  have e := MatrixImage.prepared main h z hpos hn bound hs gap
  refine ⟨z.degree,e.param,e.scale,e.five,?_,?_⟩
  · apply Word.congr (Socle.Input.prepare e)
    intro i
    exact congrArg (Codec.permutation (a i).degree).list.put
      (Atom.Route.visible_full (MatrixImage.view (a i)) (base (a i) (P i))
        (MatrixImage.rows (a i) (hs i) (gap i)) (roots _ _ _ _)).symm
  · apply Word.congr e.ker
    intro i
    apply congrArg (Codec.permutation (a i).degree).list.put
    exact ((List.map_map (l := lowList (a i) (P i)) (g := (MatrixImage.view (a i)).act)
      (f := (base (a i) (P i)).subtype)).symm.trans
      (congrArg (List.map (MatrixImage.view (a i)).act)
        (GI.Service.liftList_map _ _ (included (a i) (P i))))).symm

end Layer

end Summand

end Node

end GI.LogSquared.FrameRAM
end
