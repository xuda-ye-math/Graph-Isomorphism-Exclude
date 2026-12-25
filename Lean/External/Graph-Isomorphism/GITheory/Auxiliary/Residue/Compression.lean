module

public import GITheory.Auxiliary.Residue.Rule

@[expose] public section

/-!
# A single action and a final comparison on a word space

If every group element passes the kernel test, the action descends
to the first image. A section of the first evaluation is sufficient
to calculate both the action and the final injection.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {A : Type*} [Ring A] [Algebra F A]
variable {B : Type*} [Ring B] [Algebra F B]
variable {G : Type*} [Group G]

structure Slice (F G A B : Type*) [Field F] [Group G] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] where
  U : Submodule F A
  action : LinearRight F G U
  last : U →ₗ[F] B
  injective : Function.Injective last

def Slice.graph (S : Slice F G A B) (g : G) : S.U →ₗ[F] A × B :=
  S.U.subtype.prod (S.last.comp (S.action.act g))

theorem Slice.valid (S : Slice F G A B) (g : G) :
    ∀ z ∈ (S.graph g).range, z.1 = 0 ↔ z.2 = 0 := by
  rintro _ ⟨x,rfl⟩
  change x.val = 0 ↔ S.last (S.action.act g x) = 0
  rw [map_eq_zero_iff _ S.injective,map_eq_zero_iff _ (S.action.bijective g).injective]
  exact ⟨fun h => Subtype.ext h,fun h => h ▸ rfl⟩

namespace Rule

variable (P : Rule F G D A B)

structure Section where
  take : P.left.range → D
  lift : ∀ x, P.left (take x) = x.val

variable {P} (h : ∀ g, P.aligned g)

include h in
theorem same (g : G) {x y : D} (e : P.left x = P.left y) :
    P.right (P.action.act g x) = P.right (P.action.act g y) := by
  have f := ((P.criterion g).mp (h g) (x-y)).mp (by rw [map_sub,e,sub_self])
  rwa [map_sub,map_sub,sub_eq_zero] at f

include h in
theorem equivalent {x y : D} : P.left x = P.left y ↔ P.right x = P.right y := by
  have f := (P.criterion 1).mp (h 1) (x-y)
  rwa [P.action.act_one,map_sub,map_sub,sub_eq_zero,sub_eq_zero] at f

include h in
theorem same_left (g : G) {x y : D} (e : P.left x = P.left y) :
    P.left (P.action.act g x) = P.left (P.action.act g y) :=
  (equivalent h).mpr (same h g e)

variable (s : P.Section)

include h in
def descend : LinearRight F G P.left.range where
  act g :=
    { toFun x := P.left.rangeRestrict (P.action.act g (s.take x))
      map_add' x y := by
        apply Subtype.ext
        exact (same_left h g (x := s.take (x+y)) (y := s.take x + s.take y)
          (by rw [s.lift,map_add,s.lift,s.lift]; rfl)).trans
          (by rw [map_add,map_add]; rfl)
      map_smul' c x := by
        apply Subtype.ext
        exact (same_left h g (x := s.take (c • x)) (y := c • s.take x)
          (by rw [s.lift,map_smul,s.lift]; rfl)).trans
          (by rw [map_smul,map_smul]; rfl) }
  act_one x := Subtype.ext (by
    change P.left (P.action.act 1 (s.take x)) = _
    rw [P.action.act_one,s.lift])
  act_mul g k x := Subtype.ext (by
    change P.left (P.action.act (g*k) (s.take x)) = _
    rw [P.action.act_mul]
    exact same_left h k (s.lift (P.left.rangeRestrict (P.action.act g (s.take x)))).symm)

include h in
def compress : Slice F G A B where
  U := P.left.range
  action := descend h s
  last :=
    { toFun x := P.right (s.take x)
      map_add' x y := by
        rw [← map_add]
        exact (equivalent h).mp (by rw [s.lift,map_add,s.lift,s.lift]; rfl)
      map_smul' c x := by
        change _ = c • _
        rw [← map_smul]
        exact (equivalent h).mp (by rw [s.lift,map_smul,s.lift]; rfl) }
  injective := by
    intro x y he
    have e := (equivalent h).mpr (show P.right (s.take x) = P.right (s.take y) from he)
    rw [s.lift,s.lift] at e
    exact Subtype.ext e

include h in
theorem graph_eval (g : G) (x : P.left.range) :
    (compress h s).graph g x = P.pair g (s.take x) := by
  apply Prod.ext
  · exact (s.lift x).symm
  · exact (equivalent h).mp (s.lift (P.left.rangeRestrict (P.action.act g (s.take x))))

include h in
theorem compressed (g : G) :
    ((compress h s).graph g).range = (P.pair g).range := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨s.take x,(graph_eval h s g x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨P.left.rangeRestrict x,?_⟩
    rw [graph_eval]
    exact Prod.ext (s.lift (P.left.rangeRestrict x)) (same h g (s.lift (P.left.rangeRestrict x)))

end Rule

end GI.Auxiliary.Residue
