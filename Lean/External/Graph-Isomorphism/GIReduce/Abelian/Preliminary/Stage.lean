module

public import GIReduce.Abelian.Preliminary.Dialogue
public import GITheory.Bound.Intersection.Paired

@[expose] public section

/-!
# Three stages of an exceptional preliminary query

Matching is local. The ordinary test creates at most one child.
The final paired coset is an equation input with discrepancies in
a specified abelian group. A service is only required to solve such
a coset when the discrepancy condition has been proved.
-/

namespace GI.Abelian.Preliminary

open GI.Faithful GI.FiniteAlgebra.Transport

structure Test (P : Type*) where
  left : GeneratorCoset P
  right : GeneratorCoset P

namespace Test

variable {P : Type*} [Group P] (t : Test P)

def target := t.left.solutions ∩ t.right.solutions

def Correct (a : Option (GeneratorCoset P)) := answers a = t.target

end Test

inductive Stage (H P U : Type)
  | matching (t : Test P)
  | ordinary (t : Test U)
  | centers (p : GeneratorCoset (H × H))

namespace Stage

variable {H P U : Type} {G : Type*}

def Reply : Stage H P U → Type _
  | .matching _ => Option (GeneratorCoset P)
  | .ordinary _ => Option (GeneratorCoset U)
  | .centers _ => Option (GeneratorCoset (H × H))

inductive Schedule : List (Stage H P U) → Prop
  | none : Schedule []
  | single (x : Test U) : Schedule [.ordinary x]
  | stop (x : Test P) : Schedule [.matching x]
  | pair (x : Test P) (y : Test U) : Schedule [.matching x,.ordinary y]
  | full (x : Test P) (y : Test U) (p : GeneratorCoset (H × H)) :
      Schedule [.matching x,.ordinary y,.centers p]

variable [Group H] [Group G] [Group P] [Group U]

def Aligned (q : H →* G) (Z : Subgroup G) (p : GeneratorCoset (H × H)) :=
  ∀ x ∈ p.solutions, q x.1 * (q x.2)⁻¹ ∈ Z

def Good (q : H →* G) (Z : Subgroup G) (s : Stage H P U) : Reply s → Prop :=
  match s with
  | .matching t => t.Correct
  | .ordinary t => t.Correct
  | .centers p => fun a => Aligned q Z p →
      answers a = p.solutions ∩ (equalPairs q q : Set (H × H))

end Stage

variable {H G : Type*} [Group H] [Group G]

def firstCopy (r : Request H) : GeneratorCoset H := ⟨r.first,1⟩

theorem firstCopy_eq (r : Request H) : (firstCopy r).solutions = (r.left : Set H) := by
  ext g
  rw [GeneratorCoset.solutions,mem_rightSet]
  change g * (1 : H)⁻¹ ∈ r.left ↔ g ∈ r.left
  rw [inv_one,mul_one]

theorem firstCopy_image (r : Request H) (q : H →* G) :
    q '' (firstCopy r).solutions = (r.left.map q : Set G) := by
  rw [firstCopy_eq]
  rfl

def exit (t : Option (GeneratorCoset (H × H))) :=
  t.map (GeneratorCoset.project (MonoidHom.fst H H))

theorem exit_exact (t : Option (GeneratorCoset (H × H))) :
    answers (exit t) = Prod.fst '' answers t := by
  cases t with
  | none => exact (Set.image_empty _).symm
  | some p => exact p.project_correct _

theorem exit_length {t : Option (GeneratorCoset (H × H))}
    (b : GeneratorCoset H) (hb : exit t = some b) :
    ∃ p, t = some p ∧ b.generators.length = p.generators.length := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨p,hp,List.length_map _⟩

end GI.Abelian.Preliminary
