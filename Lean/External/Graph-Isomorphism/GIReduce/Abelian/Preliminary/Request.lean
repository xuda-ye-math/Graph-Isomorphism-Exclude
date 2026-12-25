module

public import GIReduce.Abelian.Preliminary.Chart
public import GITheory.Abelian.Preliminary.Normalize

@[expose] public section

/-!
# Preliminary requests on the chart domain

The first side is a subgroup and the second side is a right coset.
Correctness is required after mapping to the denoted group, so a
successful reply need only supply lifts of its generators. Paired
sifting takes care of all invisible choices in the final projection.
-/

namespace GI.Abelian.Preliminary

open GI.FiniteAlgebra.Transport

structure Request (H : Type*) where
  first : List H
  second : GeneratorCoset H

namespace Request

variable {H G Q I : Type*} [Group H] [Group G] [Group Q]
  {K : I → Type*} [∀ i, Group (K i)] (r : Request H)

def left : Subgroup H := listGroup r.first

def right : Subgroup H := listGroup r.second.generators

def target (q : H →* G) : Set G :=
  (↑(r.left.map q) : Set G) ∩ q '' r.second.solutions

abbrev Reply (_r : Request H) := Option (GeneratorCoset H)

def Good (q : H →* G) (t : r.Reply) : Prop := q '' answers t = r.target q

def Normalized (q : H →* G) (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) : Prop :=
  Direct π e (r.left.map q) (r.right.map q) (q r.second.rep)

theorem target_eq (q : H →* G) :
    r.target q = (↑(r.left.map q) : Set G) ∩ RightSet (r.right.map q) (q r.second.rep) := by
  rw [target,GeneratorCoset.solutions,project_coset]
  rfl

end Request

section Chart

variable {D U G P X Y : Type*} [Group D] [Group U] [Group G] [Group P]
  (f : D →* U) (φ : U →* P) (s : List D) (v : GeneratorCoset φ.range)

def chartRequest : Request φ.range := ⟨s.map (φ.rangeRestrict.comp f),v⟩

variable (q : U →* G) (hφ : φ.ker ≤ q.ker) (hs : listGroup s = ⊤)

include hs

theorem chartRequest_left :
    ((chartRequest f φ s v).left.map (chartDenote q φ hφ)) = (q.comp f).range := by
  rw [Request.left,chartRequest,listGroup_map,Subgroup.map_map,chartDenote_comp,hs,Subgroup.map_top]

theorem chartRequest_target (S : Set G) (hv : chartDenote q φ hφ '' v.solutions = S) :
    (chartRequest f φ s v).target (chartDenote q φ hφ) = (↑(q.comp f).range : Set G) ∩ S := by
  rw [Request.target,chartRequest_left f φ s v q hφ hs]
  exact congrArg (fun T => (↑(q.comp f).range : Set G) ∩ T) hv

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (r : List U) (hr : listGroup r = q.ker) (L : GI.Service.Domain D X)
  (R : GI.Service.Domain φ.range Y)

include hr in
theorem restore_request (t : (chartRequest f φ s v).Reply)
    (ht : (chartRequest f φ s v).Good (chartDenote q φ hφ) t) :
    answers (chartAnswer f φ s r L R t) =
      (↑(φ.comp f).range : Set P) ∩ φ '' (q ⁻¹' (chartDenote q φ hφ '' v.solutions)) :=
  chart_exact f φ s r L R q hφ hs hr _ t
    (ht.trans (chartRequest_target f φ s v q hφ hs _ rfl))

end Chart

end GI.Abelian.Preliminary
