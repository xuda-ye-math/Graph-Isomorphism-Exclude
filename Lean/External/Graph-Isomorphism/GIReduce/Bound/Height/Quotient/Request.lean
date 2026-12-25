module

public import GIReduce.Bound.Height.Upper
public import GIReduce.Bound.Ordinary.Rows.Image
public import GITheory.Bound.Cyclic.Paired

@[expose] public section

/-!
# A quotient request on the same permutation group

Enlarge both input cosets by the new denominator. The operation
uses the given lists, retaining the same representatives. Original
ambient generators and enlarged lists are compressed separately.
-/

namespace GI.Faithful.Layer.Slice

open GI.Service

variable {d : ℕ} {j : Internal d} (B : Slice j.base)
    (hb : j.cover.denominator ≤ B.group)

def compressedCover : Cover (Fin j.degree) where
  group := j.cover.group
  generators := j.base.domain.reduce j.cover.generators
  generated := (j.base.domain.reduce_eq _).trans j.cover.generated
  denominator := B.group
  normal := B.normal
  relations := B.gens
  denominator_generated := B.generated

section

variable {J : TopBase d} (B : Slice J)

def extended (a : GeneratorCoset J.cover.group) : GeneratorCoset J.cover.group :=
  ⟨J.domain.reduce (a.generators ++ B.gens),a.rep⟩

theorem extended_full (a : GeneratorCoset J.cover.group) :
    B.group ≤ listGroup (B.extended a).generators := by
  rw [extended,Domain.reduce_eq,listGroup_append,B.generated]
  exact le_sup_right

theorem extended_exact (a : GeneratorCoset J.cover.group) :
    (B.extended a).solutions = B.cover.project ⁻¹' (B.cover.project '' a.solutions) := by
  rw [← GeneratorCoset.project_correct,← Adjust.enlarge_exact B.cover.project B.gens
    (B.generated.trans B.cover.ker_project.symm)]
  rw [GeneratorCoset.solutions,extended,Domain.reduce_eq]
  rfl

end

def upperRequest (hb : j.cover.denominator ≤ B.group) : Internal d where
  degree := j.degree
  cover := B.compressedCover
  classBound := (B.enlarge hb).classBound
  left := B.extended j.left
  right := B.extended j.right
  left_full := B.extended_full _
  right_full := B.extended_full _

theorem upper_compact : (B.upperRequest hb).Compact := by
  have h (s : List j.cover.group) : (j.base.domain.reduce s).length ≤ j.degree ^ 2 := by
    have ht := j.base.domain.reduce_bound s
    rw [Fintype.card_fin] at ht
    exact ht
  exact ⟨h _,B.length,h _,h _⟩

theorem upper_size : (B.upperRequest hb).measure ≤ (j.degree+2)^5 :=
  (B.upperRequest hb).compressed_size (B.upper_compact hb)

theorem upper_target :
    (B.upperRequest hb).target =
      B.cover.project ⁻¹' ((B.cover.project '' j.left.solutions) ∩
        (B.cover.project '' j.right.solutions)) := by
  exact congrArg₂ (fun x y : Set j.base.cover.group => x ∩ y)
    (B.extended_exact j.left) (B.extended_exact j.right)

theorem upper_exact (z : (B.upperRequest hb).Reply)
    (hz : (B.upperRequest hb).Good z) :
    (GeneratorCoset.interpret z).solutions =
      B.cover.project ⁻¹' ((B.cover.project '' j.left.solutions) ∩
        (B.cover.project '' j.right.solutions)) :=
  hz.1.trans (B.upper_target hb)

end GI.Faithful.Layer.Slice



