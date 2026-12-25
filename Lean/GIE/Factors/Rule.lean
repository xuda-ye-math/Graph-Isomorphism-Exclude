module

public import GIE.Factors.Assembly

@[expose] public section

/-! # Factor transport, independent of the size of the auxiliary row domain -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}
open GI.Tables.Label GI.Tables.Label.Columns
variable {T : Type} [Group T] {r : ℕ}
open GI.Tables GI.Tables.Fixed.Joint GI.RAM.First.Direct.Coordinate
variable {a : ℕ}

open GI.RAM.First
variable (h : ¬q.comm)

abbrev power := (seed h).reps.length

theorem pos : 0 < power h := (seed h).positive

theorem realizes [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T]
    (c : Chart q (power h) T) (A : Alphabet T u)
    (j : (seed h).T ≃* T)
    (hc : ∀ i x, c ((seed h).insert i x) = Factors.single i (j x))
    (f : Rule (seed h) u)
    (he : ∀ g hf, f g hf = A.perm
      ((j.symm.trans (Affine.Chart.Transport.turn (seed h) g hf)).trans j)) :
    Realizes (seed h) f ((Chart.points c A).comap (sectionOf h).acting.subtype) := by
  intro g y
  let i := column y
  let w := seed h
  have hm := located w i g.val
  have ht := Affine.Chart.Transport.target w j c hc A.t A.nt i _ g.val hm
  have hp := Affine.Chart.Transport.transport w j c hc A.t A.nt i _ g.val hm
  change tag (Chart.dest c A i g.val) (Chart.move c A i g.val (point y)) = _
  change Chart.dest c A i g.val = _ at ht
  change Chart.spin c A i g.val = _ at hp
  exact congrArg₂ tag ht (DFunLike.congr_fun ((congrArg A.perm hp).trans (he _ _).symm) (point y))

def little : Detector q :=
  Chart.detector (seed h).split (elements (seed h).number) (pos h)

theorem small_realizes :
    Realizes (seed h) (Direct.Coordinate.numbered (seed h))
      ((Chart.points (seed h).split (elements (seed h).number)).comap (sectionOf h).acting.subtype) :=
  realizes h _ _ (MulEquiv.refl _) (Affine.Chart.Transport.split_insert (seed h)) _ (fun _ _ => rfl)

theorem little_split (u : (little h).agrees) : q.split :=
  Chart.element_split (seed h).split (seed h).number u

end GIE.Descent.Gap
