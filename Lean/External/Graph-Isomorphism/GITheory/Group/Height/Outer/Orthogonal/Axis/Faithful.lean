module

public import GITheory.Group.Height.Outer.Orthogonal.Axis.Boundary

@[expose] public section

/-!
# The ordered pair acts faithfully on translation coefficients

Fixing all translations and preserving the opposite axis fixes the
affine chart pointwise. The boundary argument extends this to all
conjugates of the first translation group. The simple image then
acts faithfully on these axes.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal Subgroup

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z} (hr : Regular R)
    (q : Omega R →* T) (hq : Function.Surjective q) (hk : q.ker ≤ center (Omega R))

include hk in
theorem translations_normalizer_ne_top : normalizer (translations hr q : Set T) ≠ ⊤ := by
  intro hn
  have hm : q (flip hr) ∈ normalizer (translations hr q) := hn.symm ▸ mem_top _
  obtain ⟨c,hc,he⟩ := flip_left hr
  obtain ⟨d,_,hd⟩ := (mem_axis _).mp ((translations_normalizer_iff hr q hk _).mp hm)
  have h := congrArg (fun v : Model F Z => v.1.2) (he.symm.trans hd)
  simp [left,right,hc] at h

variable [IsSimpleGroup T]

include hq hk

theorem pair_eq_one (a : pair hr q) (ha : ∀ x, a.val (q (shift hr x)) = q (shift hr x)) :
    a = 1 := by
  obtain ⟨ht,ho⟩ := (mem_pair hr q _).mp a.property
  have hf (x : Z) : (affine hr q x).map a.val.toMonoidHom = affine hr q x := by
    rw [affine_eq,map_conj,ho,ha]
  apply Subtype.ext
  apply fixed_conjugates _ (translations_normalizer_ne_top hr q hk) a.val ht
  intro t
  obtain ⟨g,rfl⟩ := hq t
  exact axisRoot_fixed hr q hk hq a.val ht hf g

theorem pair_ext {a b : pair hr q}
    (he : ∀ x, a.val (q (shift hr x)) = b.val (q (shift hr x))) : a = b := by
  apply inv_mul_eq_one.mp
  apply pair_eq_one hr q hq hk
  intro x
  change a.val.symm (b.val (q (shift hr x))) = _
  rw [← he,a.val.symm_apply_apply]

end GI.Height.OuterBudget.Quad
