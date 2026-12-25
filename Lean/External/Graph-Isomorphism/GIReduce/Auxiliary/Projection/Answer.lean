module

public import GIReduce.Auxiliary.Projection.Run

@[expose] public section

/-!
# Semantics of each projection exit

A failed projection gives a proper constraint on the entire product.
At a common exit both allowed groups cover every label. The equation
is still exact when restricted to those two groups.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Branch

variable {T : Set G} {n : ℕ} (t : Branch A x T n)

def restriction := A.question t.coeff x t.target

theorem closed : TernaryClosed t.restriction := Side.closed t.commute _ _

theorem pull {J : Type*} [Group J] (f : J →* G) (hf : Function.Surjective f)
    {U : Set J} (h : f '' U ⊆ T) :
    U ⊆ f ⁻¹' t.restriction ∧ f ⁻¹' t.restriction ≠ Set.univ ∧
      TernaryClosed (f ⁻¹' t.restriction) := by
  refine ⟨fun z hz => t.covers (h ⟨z,hz,rfl⟩),?_,?_⟩
  · intro e
    have he := Set.preimage_eq_univ_iff.mp e
    rw [Set.range_eq_univ.mpr hf] at he
    exact t.proper (Set.eq_univ_of_univ_subset he)
  · intro a b c ha hb hc
    rw [Set.mem_preimage,map_mul,map_mul,map_inv]
    exact t.closed ha hb hc

end Branch

namespace Common

variable [Finite (RowEnd F V)] {n : ℕ} {l : List G} {r : List H}
variable (C : Common A B x y l r n)

theorem spaces :
    C.stage.U = C.stage.W ∧ C.stage.U = space C.stage.D x ∧
      C.stage.U = space C.stage.E x :=
  C.stage.common C.fixed

theorem full (g : G) (h : H) :
    (∃ u : A.coeffˣ, (g,u) ∈ A.allowed C.stage.U) ∧
    (∃ v : B.coeffˣ, (h,v) ∈ B.allowed C.stage.W) :=
  ⟨C.records.left.lifts.surjective g,C.records.right.lifts.surjective h⟩

theorem exact (g : G) (h : H) :
    (g,h) ∈ A.solutions B x y ↔
    ∃ (u : A.coeffˣ) (v : B.coeffˣ), (g,u) ∈ A.allowed C.stage.U ∧
      (h,v) ∈ B.allowed C.stage.W ∧
      push (push x (A.matrix (g,u))) (B.matrix (h,v)) = push x (extend C.value) := by
  rw [← C.same,C.image]
  constructor
  · rintro ⟨u,v,he⟩
    have hp := C.live.allowed he
    exact ⟨u,v,hp.1,hp.2,he⟩
  · rintro ⟨u,v,_,_,he⟩
    exact ⟨u,v,he⟩

end Common

end GI.Auxiliary.Projection
