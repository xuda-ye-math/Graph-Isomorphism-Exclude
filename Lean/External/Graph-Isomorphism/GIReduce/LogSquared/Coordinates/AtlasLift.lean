module

public import GIReduce.LogSquared.Coordinates.AtlasKernel
public import GIReduce.Algebra.Finite.Transport.Result

@[expose] public section

/-!
# The full inverse image of the joint subgroup and the exact answer downstairs
-/

namespace GI.LogSquared.Coordinates


noncomputable section
open GI.Position.Batches.Mixed GI.Vector.Coordinates Equiv
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    (A : Layout G X ι) (w : ι → ℕ) (u p : ℕ)

namespace Atlas
variable {A w u p} (D : Atlas A w u p)

open GI.FiniteAlgebra

variable [DecidableEq X] [DecidableEq G]

def lifts : GI.Faithful.Lifts D.projection ⊤ where
  pick := D.sectionAt
  inside _ _ := Subgroup.mem_top _
  maps y _ := D.section_exact y
  kernel := D.kernel
  kernel_eq := by rw [top_inf_eq,D.kernel_exact]

def raised (s : List A.ambient) : List D.lifted.ambient :=
  s.map D.sectionAt ++ D.kernel

theorem raised_exact (s : List A.ambient) :
    listGroup (D.raised s) = (listGroup s).comap D.projection := by
  have he : listGroup s ≤ (⊤ : Subgroup D.lifted.ambient).map D.projection := by
    rw [Subgroup.map_top_of_surjective _ D.onto]
    exact le_top
  exact (D.lifts.generated s he).trans (top_inf_eq _)

theorem raised_length {r : ℕ} (h : LinearLayout A w u r p) (s : List A.ambient) :
    (D.raised s).length ≤ s.length + u * 2^(r^2) := by
  rw [raised,List.length_append,List.length_map]
  exact Nat.add_le_add_left (D.kernel_length h) _

def hits {B : Type} [Group B] (s : List B) (test : B → Prop) : Set B :=
  {g | g ∈ listGroup s ∧ test g}

theorem hits_exact (s : List A.ambient) (test : A.ambient → Prop) :
    hits (D.raised s) (test ∘ D.projection) = D.projection ⁻¹' hits s test := by
  unfold hits
  rw [D.raised_exact]
  rfl

def descend {b : ℕ} (s : List A.ambient) (test : A.ambient → Prop)
    (answer : Dispatch.Result (hits (D.raised s) (test ∘ D.projection)) 0 b) :
    Dispatch.Result (hits s test) 0 b where
  answer := Dispatch.Result.shift D.projection 1 answer.answer
  correct := by
    rw [Dispatch.Result.shift_exact,answer.correct,D.hits_exact]
    simp only [mul_one]
    exact Set.image_preimage_eq _ D.onto
  work := answer.work
  bound := answer.bound

end Atlas
end
end GI.LogSquared.Coordinates

