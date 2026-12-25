module

public import GIReduce.Bound.LogSquared.Affine.Triple
public import GIReduce.Vector.Affine.Entries.Letters

@[expose] public section

/-!
# A lifted element with a short automorphism orbit

Below the order threshold use the regular action of just one factor
and lift the selected entry by paired sifting. Above the threshold,
the three-cycle search already returns a lift.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
open GI.Tables.Fixed GI.Tables.Fixed.Joint
variable [DecidableEq P] (w : x.Seed) (i : w.Index)

structure Marker (w : x.Seed) (i : w.Index) where
  lift : w.lift i
  nontrivial : w.projection i lift ≠ 1
  short : (ShortClass.orbit (w.projection i lift)).ncard ≤ d ^ ShortClass.degreePower

def table := (List.finRange (w.order i)).map (w.enumerate i).symm

theorem full (y : w.image i) : y ∈ table w i :=
  List.mem_map.mpr ⟨_,List.mem_finRange _,(w.enumerate i).symm_apply_apply y⟩

theorem faithful (T : Type) [Group T] : Function.Injective (Numbering.regular T).toPerm := by
  intro g h e
  have he := DFunLike.congr_fun e 1
  simpa only [RightAction.toPerm_apply,Numbering.regular,one_mul,inv_inj] using he

def listed (main : CFSG) : Marker w i := by
  letI := w.imageEq i
  letI := Fintype.ofEquiv (Fin (w.order i)) (w.enumerate i).symm
  let u := table w i
  let z := Sparse.marker (w.enumerate i)
  let y := ShortClass.choose u z u
  let f := w.projection i
  let D := N.domain.restrict (w.lift i)
  let s := (w.liftedGenerators i).map (fun a => (a,f a))
  let g := Paired.lift D.ρ (Numbering.regular _) N.domain.points u s y
  have h : w.projection i g = y :=
    Paired.lift_correct D.ρ (Numbering.regular _) N.domain.points u N.domain.covers
      (full w i) D.faithful (faithful _) s
      (Recognition.graph_generates f _ (w.liftedGenerators_eq i)) y (w.projection_onto i y)
  refine ⟨g,?_,?_⟩
  · rw [h]
    exact ShortClass.valid u (Sparse.nontrivial (w.enumerate i)) u
  · rw [h]
    exact ShortClass.selected u main (w.embeds_image i) (full w i) z

def large (main : CFSG) (hu : w.Large i) : Marker w i := by
  letI := w.imageEq i
  let y := w.presentation i hu
  let r := y.search
  let t := y.sample r.hit
  exact ⟨r.hit.g,nonidentity t,triple_orbit t main (w.embeds_image i)⟩

noncomputable def select (main : CFSG) : Marker w i :=
  if h : w.order i ≤ Job.Seed.cap d Chief.tablePower then listed w i main
  else large w i main (w.large_order i main.aut (lt_of_not_ge h))

end GI.LogSquared.Affine
