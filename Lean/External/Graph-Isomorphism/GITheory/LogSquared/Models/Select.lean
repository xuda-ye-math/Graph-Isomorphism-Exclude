module

public import GITheory.LogSquared.Models.Checked

@[expose] public section

/-!
# Soundness and completeness of the search at a fixed parameter
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable [DecidableEq T] {u : List T} [DecidableEq F] [Finite F] {b : Parameter}

def selectTag (u : List T) (s : CoverTable F) (b : Parameter) : Option (Tag F b.m) :=
  (tags s b).find? (accepts u s b)

theorem select_sound (hu : ∀ x, x ∈ u) (s : CoverTable F) {t : Tag F b.m}
    (he : selectTag u s b = some t) : Eligible b t ∧ Certified u s b t :=
  ⟨(mem_tags s t).mp (List.mem_of_find?_eq_some he),
    (accepts_iff hu s t).mp (List.find?_some he)⟩

theorem Located.accepted (h : Located u F b) (s : CoverTable F) :
    ∃ t ∈ tags s b, accepts u s b t = true := by
  rcases h with hl|⟨n,hm,hs⟩|⟨r,ha,hs⟩|ho
  · exact ⟨.sl,(mem_tags s _).mpr trivial,Option.isSome_iff_exists.mpr
      ((special s b.m).found hl)⟩
  · have hn : b.m/2 = n := by omega
    refine ⟨.sp,(mem_tags s _).mpr (show b.m = 2*(b.m/2) by omega),?_⟩
    rw [accepts,hn]
    exact Option.isSome_iff_exists.mpr ((spTable s n).found hs)
  · have hr : b.a/2 = r := by omega
    refine ⟨.su,(mem_tags s _).mpr (show b.a = (b.a/2)*2 by omega),?_⟩
    rw [accepts,hr]
    exact Option.isSome_iff_exists.mpr ((suTable s _ _).found hs)
  · obtain ⟨A,hA,hg⟩ := ho s.rows s.all
    rw [← omega_value] at hg
    exact ⟨.quad A,(mem_tags s _).mpr ((polarTest_iff s.all _).mp (List.mem_filter.mp hA).2),
      Option.isSome_iff_exists.mpr ((orthogonalTable s A).found hg)⟩

theorem select_complete (s : CoverTable F) (h : Located u F b) :
    ∃ t, selectTag u s b = some t := by
  cases he : selectTag u s b with
  | some t => exact ⟨t,rfl⟩
  | none =>
    obtain ⟨t,ht,ha⟩ := h.accepted s
    exact (List.find?_eq_none.mp he _ ht ha).elim

end GI.LogSquared.Models

