module

public import GIReduce.Bound.Height.Align.Residual

@[expose] public section

/-!
# Returning pairs and skipping an empty row family

A skipped display needs only the first upper correlation. Otherwise
undo the common translation on the constrained answer. Both paths
retain quadratic bounds even if the oracle outputs are malformed.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} (F : Frame j)

abbrev PairedAnswer (j : Internal d) := Answer (j.cover.group × j.cover.group)

def skipPairs (w : GeneratorCoset (j.cover.group × j.cover.group)) : PairedAnswer j :=
  some ((F.fitCoset w).project F.Fiber.subtype)

theorem skipPairs_short (w : GeneratorCoset (j.cover.group × j.cover.group)) :
    Tables.Compact (j.degree+j.degree) (F.skipPairs w) := by
  intro z h
  cases Option.some.inj h
  rw [GeneratorCoset.project,List.length_map]
  exact F.fitCoset_length w

theorem skipPairs_exact (w : GeneratorCoset (j.cover.group × j.cover.group))
    (hw : w.solutions ⊆ F.Fiber) :
    values (F.skipPairs w) = w.solutions :=
  (GeneratorCoset.project_correct _ _).trans (F.fitCoset_exact w hw)

theorem no_marks (b : Bool) (h : F.positionCount b = 0) :
    (F.marked b).ker = ⊤ := by
  apply top_unique
  intro g _
  rw [MonoidHom.mem_ker]
  apply Equiv.ext
  intro p
  have hlt := (F.positionNumber b p.1).isLt
  omega

namespace Stage

variable {F} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (R : Slice j.base)
    {X Y : Set j.cover.group}
    (hw : w.solutions = pairedSet s.slice.pairMap X Y) (hr : s.Remainder R)

include hw in
theorem upper_fiber : w.solutions ⊆ F.Fiber := by
  intro p hp
  rw [hw] at hp
  exact (F.fiber_iff p).mpr (s.inside ((s.slice.agree_pair _ _).mp hp.2.2))

include hw hr in
theorem skip_exact (h : F.positionCount b = 0) :
    values (F.skipPairs w) = pairedSet R.pairMap X Y := by
  rw [F.skipPairs_exact w (s.upper_fiber w hw),hw]
  ext p
  change _ ∧ _ ∧ s.slice.pairMap p.1 = s.slice.pairMap p.2 ↔
    _ ∧ _ ∧ R.pairMap p.1 = R.pairMap p.2
  rw [s.slice.agree_pair,R.agree_pair]
  have ha := s.remainder_iff R hr (p.1*p.2⁻¹)
  rw [F.no_marks b h] at ha
  exact and_congr_right' (and_congr_right' (ha.trans
    (and_iff_left (Subgroup.mem_top _))).symm)

include hw hr in
theorem goal_empty (hz : s.goal w = ∅) :
    (∅ : Set (j.cover.group × j.cover.group)) = pairedSet R.pairMap X Y := by
  have h : s.limited w = ∅ := (s.place_exact w).symm.trans (hz ▸ Set.image_empty _)
  have he : s.selected w = ∅ := Set.eq_empty_of_subset_empty (fun _ hp => h ▸ hp.1)
  rw [← s.selected_exact w R hw hr,he,Set.image_empty]

variable (z : GeneratorCoset (s.G w × s.G w)) (r : (s.secondRequest w z).Reply)

def output : PairedAnswer j :=
  (s.restricted w z r).map (translateAlong F.Fiber.subtype (w.rep.1,w.rep.1))

theorem output_short : Tables.Compact (j.degree+j.degree) (s.output w z r) := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hy
  rw [translateAlong,List.length_map]
  exact s.restricted_compact w z r a ha

theorem output_eq :
    values (s.output w z r) = undo w '' (F.Fiber.subtype '' values (s.restricted w z r)) := by
  unfold output
  cases s.restricted w z r with
  | none =>
    change (∅ : Set (j.cover.group × j.cover.group)) = _ '' (_ '' ∅)
    rw [Set.image_empty,Set.image_empty]
  | some a =>
    rw [Set.image_image]
    exact translateAlong_exact F.Fiber.subtype (w.rep.1,w.rep.1) a

include hw hr in
theorem output_exact (hz : z.solutions = s.goal w) (hq : (s.secondRequest w z).Good r) :
    values (s.output w z r) = pairedSet R.pairMap X Y := by
  rw [s.output_eq,values,s.restricted_exact w z hz r hq]
  exact s.selected_exact w R hw hr

end Stage
end GI.Faithful.Ordinary.Frame
