module

public import GIReduce.Bound.Height.Inner

@[expose] public section

/-!
# Extending the section projection to the ambient group

The projection of a normal subgroup onto a simple perfect group
extends to the whole group exactly when each ambient generator acts
by an inner automorphism of that quotient. Its extension is unique.
-/

namespace GI.Height.Compute.Extension

open Service Subgroup Function

variable {G T H X : Type} [Group G] [Group T] [Group H]
    {U : Subgroup G} [U.Normal] (p : U →* T)

def twist (g : G) := p.comp (MulAut.conjNormal g).toMonoidHom

theorem mul {a b : G} {x y : T} (hx : Conjugates p (twist p a) x)
    (hy : Conjugates p (twist p b) y) : Conjugates p (twist p (a*b)) (x*y) := by
  intro z
  change p (MulAut.conjNormal (a*b) z) = _
  rw [map_mul,MulAut.mul_apply]
  refine (hx _).trans ?_
  have h : p (MulAut.conjNormal b z) = _ := hy z
  rw [h,mul_inv_rev]
  simp only [mul_assoc]

theorem one : Conjugates p (twist p 1) 1 := by
  intro z
  change p (MulAut.conjNormal (1 : G) z) = _
  rw [map_one,MulAut.one_apply,one_mul,inv_one,mul_one]

def possible : Subgroup G where
  carrier := {g | ∃ t : T, Conjugates p (twist p g) t}
  one_mem' := ⟨1,one p⟩
  mul_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x*y,mul p hx hy⟩
  inv_mem' := by
    rintro g ⟨t,ht⟩
    refine ⟨t⁻¹,?_⟩
    intro z
    have h := ht (MulAut.conjNormal g⁻¹ z)
    change p (MulAut.conjNormal g (MulAut.conjNormal g⁻¹ z)) = _ at h
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply] at h
    rw [h,inv_inv,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
    rfl

theorem possible_of_extension (q : G →* T) (he : ∀ x : U, q x.val = p x)
    (g : G) : Conjugates p (twist p g) (q g) := by
  intro z
  change p (MulAut.conjNormal g z) = _
  rw [← he,← he,MulAut.conjNormal_apply,map_mul,map_mul,map_inv]

variable [IsSimpleGroup T] [Group.IsPerfect T] [Fintype X] [DecidableEq X] [DecidableEq T]
    (hp : Surjective p) (D : Domain T X) (t : List U) (ht : listGroup t = ⊤)
    (s : List G) (hs : listGroup s = ⊤)

def works := s.all fun g => (inner p (twist p g) t D).isSome

include hp ht hs in
theorem works_iff : works p D t s ↔ possible p = ⊤ := by
  rw [works,List.all_eq_true,← top_le_iff,← hs,listGroup,closure_le]
  simp only [inner_some _ _ _ _ ht hp]
  rfl

include hp ht in
theorem accepted (hw : possible p = ⊤) (g : G) : (inner p (twist p g) t D).isSome :=
  (inner_some _ _ _ _ ht hp).mpr (show g ∈ possible p from hw.ge (mem_top _))

variable (hw : possible p = ⊤)

def image (g : G) := (inner p (twist p g) t D).get (accepted p hp D t ht hw g)

theorem image_eq (g : G) : Conjugates p (twist p g) (image p hp D t ht hw g) :=
  (inner_iff _ _ _ _ ht hp _).mp (Option.some_get _).symm

def extend : G →* T where
  toFun := image p hp D t ht hw
  map_one' := Conjugates.unique p _ hp (image_eq _ _ _ _ _ _ _) (one p)
  map_mul' a b := Conjugates.unique p _ hp (image_eq _ _ _ _ _ _ _)
    (mul p (image_eq _ _ _ _ _ _ a) (image_eq _ _ _ _ _ _ b))

theorem extend_eq (x : U) : extend p hp D t ht hw x.val = p x := by
  apply Conjugates.unique p (twist p x.val) hp (image_eq p hp D t ht hw _)
  intro y
  change p (MulAut.conjNormal x.val y) = _
  rw [← map_inv,← map_mul,← map_mul]
  rfl

theorem onto : Surjective (extend p hp D t ht hw) := by
  intro y
  obtain ⟨x,rfl⟩ := hp y
  exact ⟨x.val,extend_eq p hp D t ht hw x⟩

theorem unique (q : G →* T) (he : ∀ x : U, q x.val = p x) :
    extend p hp D t ht hw = q := by
  ext g
  exact Conjugates.unique _ _ hp (image_eq p hp D t ht hw g) (possible_of_extension p q he g)

end GI.Height.Compute.Extension
