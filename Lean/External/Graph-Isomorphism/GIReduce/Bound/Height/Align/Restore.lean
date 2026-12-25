module

public import GIReduce.Bound.Height.Align.Stage

@[expose] public section

/-!
# Restoring the first lift

A solution of the translated intersection is returned to the original
cover by inclusion and right multiplication. Compress the resulting
list independently of the claimed output length.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group))

def target : Set (s.source w).D :=
  ((s.left w).group : Set (s.source w).D) ∩ RightSet (s.right w).group (s.offset w).val

theorem target_exact :
    (s.source w).D.subtype '' s.target w = s.slice.translated w := by
  ext g
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu
  · intro h
    have hg : g ∈ (s.source w).D := (s.source_left w).ge (Subgroup.mem_sup_left h.1)
    exact ⟨⟨g,hg⟩,h,rfl⟩

def restore (out : Option (GeneratorCoset (s.source w).D)) : j.Reply :=
  out.map fun z => Slice.upperShort (j := j)
    ⟨z.generators.map (s.source w).D.subtype,z.rep.val*w.rep.1⟩

theorem restore_length (out : Option (GeneratorCoset (s.source w).D)) :
    ∀ y, s.restore w out = some y → y.generators.length ≤ j.degree^2 := by
  intro y hy
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact Slice.upperShort_bound _

theorem restore_exact (out : Option (GeneratorCoset (s.source w).D)) :
    (GeneratorCoset.interpret (s.restore w out)).solutions =
      (fun g => g*w.rep.1) '' ((s.source w).D.subtype '' (GeneratorCoset.interpret out).solutions) := by
  cases out with
  | none =>
    change (∅ : Set j.cover.group) = _ '' (_ '' ∅)
    rw [Set.image_empty,Set.image_empty]
  | some z =>
    let t : GeneratorCoset j.cover.group :=
      ⟨z.generators.map (s.source w).D.subtype,z.rep.val*w.rep.1⟩
    change (Slice.upperShort (j := j) t).solutions =
      (fun g => g*w.rep.1) '' ((s.source w).D.subtype '' z.solutions)
    rw [Slice.upperShort_exact,← GeneratorCoset.project_correct]
    ext g
    change g * (z.rep.val*w.rep.1)⁻¹ ∈ listGroup t.generators ↔
      ∃ u : j.cover.group, u * z.rep.val⁻¹ ∈ listGroup t.generators ∧ u*w.rep.1 = g
    rw [mul_inv_rev,← mul_assoc]
    constructor
    · intro h
      exact ⟨g*w.rep.1⁻¹,h,inv_mul_cancel_right _ _⟩
    · rintro ⟨u,hu,rfl⟩
      rwa [mul_inv_cancel_right]

theorem restore_good (z : GeneratorCoset j.cover.group)
    (hz : (s.slice.upperRequest s.full).Good (some z))
    (out : Option (GeneratorCoset (s.source (s.slice.correlation z)).D))
    (ho : (GeneratorCoset.interpret out).solutions = s.target (s.slice.correlation z)) :
    j.Good (s.restore (s.slice.correlation z) out) := by
  refine ⟨?_,s.restore_length _ out⟩
  rw [s.restore_exact,ho,s.target_exact]
  exact (s.slice.upper_translate s.full z hz).symm

end GI.Faithful.Ordinary.Frame.Stage
