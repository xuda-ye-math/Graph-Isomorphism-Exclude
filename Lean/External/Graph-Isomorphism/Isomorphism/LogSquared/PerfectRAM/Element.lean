module

public import Isomorphism.LogSquared.PerfectRAM.Listed

@[expose] public section

/-! # Reading the selected small marker in the image action -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.LogSquared.Affine (table listed full faithful)
open GI.Tables.Fixed GI.Tables.Fixed.Joint
open GI.LogSquared.ShortClass

namespace Source
variable (u : Source) (j : u.w.Row)

abbrev first :=
  letI := u.w.imageEq (u.label j)
  let z := table u.w (u.label j)
  GI.LogSquared.ShortClass.choose z (Sparse.marker (u.w.enumerate (u.label j))) z

theorem listed_element (main : GI.CFSG) :
    (listed u.w (u.label j) main).element = u.first j := by
  let := u.w.imageEq (u.label j)
  let := Fintype.ofEquiv (Fin (u.w.order (u.label j))) (u.w.enumerate (u.label j)).symm
  let D := u.N.domain.restrict (u.w.lift (u.label j))
  let f := u.w.projection (u.label j)
  let s := (u.w.liftedGenerators (u.label j)).map (fun a => (a,f a))
  exact GI.Paired.lift_correct D.ρ (Numbering.regular _) u.N.domain.points
    (table u.w (u.label j)) u.N.domain.covers (full u.w (u.label j))
    D.faithful (faithful _) s
    (Recognition.graph_generates f _ (u.w.liftedGenerators_eq _)) (u.first j)
    (u.w.projection_onto _ _)

end Source

open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.ShortRead

namespace Fields
variable {u : α → Source} (h : Fields Γ u)
    (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))
variable (hp : Num Γ (fun i => (Scales.mk (u i).d).P))
    (hs : ∀ i, (u i).w.order ((u i).label (j i)) ≤
      Seed.cap (u i).d GI.LogSquared.Chief.tablePower)

include h hj hp hs

set_option maxHeartbeats 680000 in
theorem marked (main : GI.CFSG) :
    Scan.Table Γ (fun i => ((u i).display (j i)).act
      (listed (u i).w ((u i).label (j i)) main).element) := by
  let v := fun i => (u i).display (j i)
  let l := fun i => table (u i).w ((u i).label (j i))
  let _ : ∀ i, IsSimpleGroup (v i).G := fun i => (u i).w.simple_image _
  let _ : ∀ i, Group.IsPerfect (v i).G := fun i => (u i).w.perfect_image _
  have r := Bilateral.Tag.selected (v := v) (l := l) (h.display j hj).1
    (h.image_roster j hj hp hs)
    (fun i => Sparse.marker ((u i).w.enumerate ((u i).label (j i))))
    (fun i => Sparse.nontrivial ((u i).w.enumerate ((u i).label (j i)))) (fun i => full (u i).w ((u i).label (j i)))
  apply Word.congr r
  intro i
  exact congrArg (Codec.permutation _).put (congrArg (v i).act
    ((u i).listed_element (j i) main).symm)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
