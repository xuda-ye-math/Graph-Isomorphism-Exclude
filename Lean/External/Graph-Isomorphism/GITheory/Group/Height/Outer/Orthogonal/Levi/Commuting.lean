module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Model

@[expose] public section

/-!
# Centralizing the translations on two opposite axes

The common fixed vectors of the first shears form exactly their
axis. Commuting with the opposite shears therefore gives an eigenvalue
on the second axis. Its eigenspace contains the full affine chart,
then the first axis by two shear differences.
-/

namespace GI.Height.OuterBudget.Quad.Levi

open GI.Orthogonal QuadraticMap Subgroup

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z}

theorem common_fixed [Nontrivial Z] (hr : R.polarBilin.Nondegenerate)
    (v : Model F Z) (hv : ∀ x, shear R x 1 v = v) :
    v = v.1.1 • left F Z := by
  obtain ⟨x,hx⟩ := exists_ne (0 : Z)
  have ht : v.1.2 = 0 := by
    have h := congrArg Prod.snd (hv x)
    simpa [shear_apply, move, smul_eq_zero, hx] using h
  have hu : v.2 = 0 := by
    apply hr.1
    intro y
    have h := congrArg (fun w : Model F Z => w.1.1) (hv y)
    simpa [shear_apply, move, ht] using h
  simp [left, Prod.ext_iff, ht, hu]

variable [Nontrivial Z] (hr : R.polarBilin.Nondegenerate)
    (hs : ∀ x, shear R x 1 ∈ Omega R)
    (g : Model F Z ≃ₗ[F] Model F Z)
    (hg : ∀ k, k ∈ Omega R → g * k = k * g)

include hr hs hg in
theorem right_scalar : ∃ c : F, c ≠ 0 ∧ g (right F Z) = c • right F Z := by
  let j := exchange F Z
  have hj : j ∈ normalizer (Omega R : Set (Model F Z ≃ₗ[F] Model F Z)) :=
    normalizer_commutator_ge_left _ _ (exchange_mem R)
  have he : j (right F Z) = left F Z := rfl
  have hfix (x : Z) : shear R x 1 (j (g (right F Z))) = j (g (right F Z)) := by
    let t := j⁻¹ * shear R x 1 * j
    have hm : t ∈ Omega R := (mem_normalizer_iff''.mp hj _).mp (hs x)
    have ht : t (right F Z) = right F Z := by
      change j.symm (shear R x 1 (j (right F Z))) = _
      rw [he, shear_left, ← he, j.symm_apply_apply]
    have h : t (g (right F Z)) = g (right F Z) := by
      rw [← mul_apply_eq_comp, ← hg t hm, mul_apply_eq_comp, ht]
    change j.symm (shear R x 1 (j (g (right F Z)))) = _ at h
    exact j.symm_apply_eq.mp h
  let c := (j (g (right F Z))).1.1
  have hc : g (right F Z) = c • right F Z := by
    apply j.injective
    rw [map_smul, he]
    exact common_fixed hr _ hfix
  refine ⟨c,?_,hc⟩
  intro h
  rw [h,zero_smul] at hc
  have hn := g.injective (hc.trans (map_zero _).symm)
  exact one_ne_zero (congrArg (fun v : Model F Z => v.1.2) hn)

include hr hs hg in
theorem commuting :
    ∃ c : F, c ≠ 0 ∧ ∀ v, g v = c • v := by
  obtain ⟨c,hc,he⟩ := right_scalar hr hs g hg
  let W := (g.toLinearMap - c • LinearMap.id : Module.End F (Model F Z)).ker
  have mem (x) : x ∈ W ↔ g x = c • x := sub_eq_zero
  have hw (u : Z) {x} (hx : x ∈ W) : shear R u 1 x ∈ W := by
    rw [mem, ← mul_apply_eq_comp, hg _ (hs u), mul_apply_eq_comp,
      (mem _).mp hx, map_smul]
  have hd (u : Z) {x} (hx : x ∈ W) : difference R u x ∈ W := W.sub_mem (hw u hx) hx
  have hb := (mem _).mpr he
  obtain ⟨u,v,hp⟩ := nonzero_pair R hr
  have hl := hd v (hd u hb)
  rw [twice, show (right F Z).1.2 = 1 from rfl, one_mul,
    W.smul_mem_iff (neg_ne_zero.mpr hp)] at hl
  have htop := span_axes R W hl hb (fun z => (shear_right R z) ▸ hw z hb)
  exact ⟨c,hc,fun x => (mem x).mp (by rw [htop]; exact Submodule.mem_top)⟩

end GI.Height.OuterBudget.Quad.Levi
