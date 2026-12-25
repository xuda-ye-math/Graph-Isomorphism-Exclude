module

public import GITheory.Group.Height.Outer.PSU.Matrix.Fibers
public import GITheory.Group.Height.Outer.PSU.Matrix.Torus
public import GITheory.Group.Height.Outer.PSU.Field.Pencil

@[expose] public section

/-!
# Additive coordinates of a unitary automorphism

Comparing products in the translation group gives the additive map and
the difference of Hermitian pairings. The split torus forces linearity
over the fixed field. Injectivity follows from pointwise fixation of
the central root group.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]

namespace FiberAction

variable {u : F} {q : SU ι F →* T} {a : MulAut T}
    {A : (ι → F) → (ι → F)} {D : (ι → F) → F} (h : FiberAction q a A D)
    (hu : star u ≠ u) (hk : q.ker ≤ Subgroup.center (SU ι F))
include h hu hk

theorem product (x y : ι → F) :
    A (x+y) = A x + A y ∧ D (x+y) = D x + D y + B x y - B (A x) (A y) := by
  obtain ⟨z,hx⟩ := exists_admissible hu x
  obtain ⟨t,hy⟩ := exists_admissible hu y
  obtain ⟨_,ex⟩ := h x z hx
  obtain ⟨_,ey⟩ := h y t hy
  obtain ⟨_,e⟩ := h _ _ (hx.mul hy)
  rw [← shift_mul x z hx y t hy,map_mul,map_mul,ex,ey,← map_mul,shift_mul] at e
  obtain ⟨ea,ed⟩ := shift_eq_projective hu q hk e.symm
  exact ⟨ea,by linear_combination ed⟩

theorem kernel (hr : ∀ z h, a (q (shift 0 z h)) = q (shift 0 z h))
    {x : ι → F} (he : A x = 0) : x = 0 := by
  obtain ⟨z,hx⟩ := exists_admissible hu x
  obtain ⟨k,ha⟩ := h x z hx
  have hk' : Admissible (0 : ι → F) (z + D x) := he ▸ k
  have ha' : q (shift x z hx) = q (shift 0 (z+D x) hk') := by
    apply a.injective
    rw [ha,hr]
    exact congrArg q (shift_eq_iff.mpr ⟨he,rfl⟩)
  exact (shift_eq_projective hu q hk ha').1

theorem scale (hs : ∀ t hn hf, a (q (torus ι t hn hf)) = q (torus ι t hn hf))
    {t : F} (hn : t ≠ 0) (hf : star t = t) (x : ι → F) :
    A (t • x) = t • A x ∧ D (t • x) = t^2 * D x := by
  obtain ⟨z,hx⟩ := exists_admissible hu x
  obtain ⟨_,ex⟩ := h x z hx
  obtain ⟨_,e⟩ := h _ _ (hx.scale hf)
  rw [← torus_shift t hn hf x z hx,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,
    hs,ex,← map_inv,← map_mul,← map_mul,torus_shift] at e
  obtain ⟨ea,ed⟩ := shift_eq_projective hu q hk e.symm
  exact ⟨ea,by linear_combination ed⟩

end FiberAction

theorem coordinates {u : F} (hu : star u ≠ u) (q : SU ι F →* T)
    (hk : q.ker ≤ Subgroup.center (SU ι F)) (a : MulAut T)
    (ht : (translations q).map a.toMonoidHom = translations q)
    (hr : ∀ z h, a (q (shift 0 z h)) = q (shift 0 z h))
    (hs : ∀ t hn hf, a (q (torus ι t hn hf)) = q (torus ι t hn hf)) :
    ∃ (A : (ι → F) →+ (ι → F)) (D : (ι → F) → F),
      Function.Injective A ∧ FixedLinear (F := F) A ∧
      (∀ x y, D (x+y) = D x + D y + B x y - B (A x) (A y)) ∧
      ∀ x z h, ∃ k, a (q (shift x z h)) = q (shift (A x) (z+D x) k) := by
  obtain ⟨A,D,h⟩ := fiber_parameters hu q a ht hr
  let e := AddMonoidHom.mk' A (fun x y => (h.product hu hk x y).1)
  refine ⟨e,D,?_,?_,fun x y => (h.product hu hk x y).2,h⟩
  · exact (injective_iff_map_eq_zero e).mpr fun _ hx => h.kernel hu hk hr hx
  intro t hf x
  by_cases hn : t = 0
  · subst t
    simp
  exact (h.scale hu hk hs hn hf x).1

end GI.Height.OuterBudget.Unitary
