module

public import GIReduce.Abelian.Types.PrincipalClip
public import GIReduce.Abelian.Types.Submit
public import GIReduce.Abelian.Preliminary.Cover.Chart

@[expose] public section

/-!
# A full direct chart from the principal denominator answer

Root generation and top readout do not depend on the answer.
The list interpreted as invisible is correct for a valid probe.
All list lengths have unconditional bounds.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q) (b : Tables.Answer (listGroup s))

def directTop : C.map.range →* Q := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  exact ChartAnswer.readTop (D.outer N.action) C.map
    (Projection.Recovery.chart_outer N.action C)
    (D.generators N.action (roster N s hs hn) N.gens (asMembers (listGroup s) s rfl))
    (D.generated _ _ _ _ (roster_full N s hs hn) N.generated (asMembers_generated _ _ _))
    R.action R.injective

def directRoots : List C.map.range := by
  let _ := labelEq N s
  exact (D.patchesOf N.action (roster N s hs hn) (asMembers (listGroup s) s rfl)).map
    C.map.rangeRestrict

omit [DecidableEq P] in
theorem direct_roots :
    listGroup (directRoots N s hs hn D C) = (directTop N s hs hn D C R).ker := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  have ht : directTop N s hs hn D C R = chartDenote (D.outer N.action) C.map
      (Projection.Recovery.chart_outer N.action C) := by
    apply MonoidHom.ext
    intro z
    obtain ⟨u,rfl⟩ := C.map.rangeRestrict_surjective z
    rw [directTop,ChartAnswer.readTop_apply,chartDenote_apply]
  rw [directRoots,listGroup_map,D.patches_generated N.action _ _
    (roster_full N s hs hn) (asMembers_generated _ _ _),ht,chartDenote_ker]

def directChart : Cover.Chart C.map.range Q (Labels N s) C.width := by
  let _ := labelEq N s
  exact {
    view := chartDomain C.map.range
    top := directTop N s hs hn D C R
    roots := directRoots N s hs hn D C
    generated := direct_roots N s hs hn D C R
    invisible := (allRows N s (anchor N s hs hn) (fun _ _ => b) hs hn D).map C.map.rangeRestrict
    clip := D.clip N.action C (roster N s hs hn) (asMembers (listGroup s) s rfl)
    rows := roster N s hs hn
    complete := roster_full N s hs hn }

theorem direct_lengths :
    (directChart N s hs hn D C R b).roots.length = (roster N s hs hn).length * s.length ∧
    (directChart N s hs hn D C R b).invisible.length ≤
      (roster N s hs hn).length * Fintype.card P ^ 2 := by
  constructor
  · simp only [directChart,directRoots,List.length_map,Projection.patchesOf,List.length_flatMap,
      List.map_const',List.sum_replicate,smul_eq_mul,asMembers,List.length_attach]
  · simp only [directChart,List.length_map]
    exact allRows_bound N s _ _ hs hn D

theorem direct_valid (hb : Ticket.Good hs hn
    (Ticket.probe (D := D) (C := C) (anchor N s hs hn)) b) :
    let _ := labelType N s hs hn
    (directChart N s hs hn D C R b).Valid
      (chartDenote (D.denote N.action) C.map C.kernel)
      (D.top N.action) (D.kernelProduct N.action) := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  constructor
  · apply MonoidHom.ext
    intro z
    obtain ⟨u,rfl⟩ := C.map.rangeRestrict_surjective z
    simp only [directChart,directTop,ChartAnswer.readTop_apply,MonoidHom.comp_apply,
      chartDenote_apply,D.denote_top]
  · intro z
    obtain ⟨u,rfl⟩ := D.denote_onto N.action z
    exact ⟨C.map.rangeRestrict u,chartDenote_apply _ _ _ _⟩
  · simp only [directChart,listGroup_map,chartDenote_ker]
    have he := allRows_eq N s (anchor N s hs hn) (fun _ _ => b) hs hn D
      (valid_of_image _ _ _ _ hb)
    exact congrArg (Subgroup.map C.map.rangeRestrict) he
  · exact D.clips N.action C (roster N s hs hn) (asMembers (listGroup s) s rfl)
      (roster_full N s hs hn) (asMembers_generated _ _ _)

end GI.Vector.Affine.Frame.Types
