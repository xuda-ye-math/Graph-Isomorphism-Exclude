module

public import Isomorphism.LogSquared.QuotientRAM.Select

@[expose] public section

/-! # Sifting a projection and conjugating back to its original position -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Piece

variable {c} (P : Piece c)

theorem adjusted (g : P.group) (j : P.Index) :
    P.action (P.select g j) =
      (c.group.subtype (P.pos j))⁻¹ * P.action (P.rootLift g j) *
      ((c.group.subtype (P.pos j))⁻¹)⁻¹ := rfl

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (p : ∀ i, Piece (z i)) (h : Given p Γ) (g : ∀ i, (p i).group)
    (hg : Scan.Table Γ (fun i => (p i).action (g i)))

include h hg

theorem root_table (j : ∀ i, (p i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (p i).action ((p i).rootLift (g i) (j i))) := by
  let v := fun i => (p i).chart
  let s := fun i => (p i).job.seed.copies.swapped (j i)
  have hs : PermList Γ (fun i => (s i).map (p i).pairAct) := by
    apply Word.congr (matrix_list p h j hj)
    intro i
    exact congrArg (Codec.permutation (n i+n i)).list.put ((p i).matrix_eq (j i)).symm
  have hv : Scan.Table Γ (fun i => (v i).act (g i)) := by
    apply Word.congr hg
    exact fun i => congrArg (Codec.permutation (n i)).put ((p i).chart_act (g i)).symm
  have hr := GI.RAM.QuarticProjection.Wide.Joint.recover v v s
    h.cover.degree h.cover.degree hs g hv
  apply Word.congr hr
  exact fun i => congrArg (Codec.permutation (n i)).put
    ((p i).chart_act ((p i).rootLift (g i) (j i)))

theorem selection_table (j : ∀ i, (p i).Index) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (p i).action ((p i).select (g i) (j i))) := by
  have d := h.cover.degree
  have a := (position p h j hj).inv d
  have r := root_table p h g hg j hj
  exact (a.mul r d).mul (a.inv d) d

end Piece

end GI.LogSquared.QuotientChief
end
