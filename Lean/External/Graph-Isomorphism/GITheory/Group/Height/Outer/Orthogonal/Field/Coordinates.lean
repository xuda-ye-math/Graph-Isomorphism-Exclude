module

public import GITheory.Group.Height.Outer.Orthogonal.Field.Pair

@[expose] public section

/-!
# Additive coordinates for the stabilizer of the ordered axes

Conjugation on the affine translations reads off an additive bijection
of the complementary space. Composition of automorphisms is composition
of their coefficient maps.
-/

noncomputable section

namespace GI.Height.OuterBudget.Quad

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hk : q.ker ≤ Subgroup.center (Omega R))

theorem shift_image (a : pair hr q) (x : Z) :
    ∃ y, a.val (q (shift hr x)) = q (shift hr y) := by
  have h : a.val (q (shift hr x)) ∈ (translations hr q).map a.val.toMonoidHom :=
    ⟨_,⟨x,rfl⟩,rfl⟩
  rw [((mem_pair hr q _).mp a.property).1] at h
  obtain ⟨y,hy⟩ := h
  exact ⟨y,hy.symm⟩

def coord (a : pair hr q) : Z ≃+ Z :=
  let f x := Classical.choose (shift_image hr q a x)
  have hf x : a.val (q (shift hr x)) = q (shift hr (f x)) :=
    Classical.choose_spec (shift_image hr q a x)
  have hi : Function.Injective f := fun _ _ he => shift_projective hr q hk
    (a.val.injective ((hf _).trans ((congrArg (fun x => q (shift hr x)) he).trans (hf _).symm)))
  { toEquiv := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
    map_add' := by
      intro x y
      apply shift_projective hr q hk
      change q (shift hr (f (x+y))) = q (shift hr (f x + f y))
      rw [← hf,shift_add,map_mul,map_mul,hf,hf,shift_add,map_mul] }

theorem on_shift (a : pair hr q) (x : Z) :
    a.val (q (shift hr x)) = q (shift hr (coord hr q hk a x)) :=
  Classical.choose_spec (shift_image hr q a x)

theorem coord_mul (a b : pair hr q) (x : Z) :
    coord hr q hk (a*b) x = coord hr q hk a (coord hr q hk b x) := by
  apply shift_projective hr q hk
  change q (shift hr _) = q (shift hr _)
  rw [← on_shift,← on_shift,← on_shift]
  rfl

@[simp] theorem coord_one (x : Z) : coord hr q hk 1 x = x := by
  apply shift_projective hr q hk
  change q (shift hr _) = q (shift hr _)
  rw [← on_shift]
  rfl

theorem coord_inv (a : pair hr q) (x : Z) :
    coord hr q hk a⁻¹ x = (coord hr q hk a).symm x := by
  apply (coord hr q hk a).injective
  rw [← coord_mul,mul_inv_cancel,coord_one,AddEquiv.apply_symm_apply]

end GI.Height.OuterBudget.Quad
