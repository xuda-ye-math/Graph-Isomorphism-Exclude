module

public import GITheory.Group.Height.Outer.Orthogonal.Translations
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Chart

@[expose] public section

/-!
# Central elements of the derived orthogonal group

The common fixed space of the translations is exactly their axis.
A central element acts by a scalar there. Transport into the affine
chart and then along all translations propagates this scalar to a
spanning set.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    [Finite F] [Finite Z] {R : QuadraticForm F Z} (hr : Regular R)

theorem fixed_by_shifts {v : Model F Z} (h : ∀ x : Z, (shift hr x).val v = v) :
    v = v.1.1 • left F Z := by
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  let _ : Nontrivial Z := Module.finrank_pos_iff.mp hr.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : Z)
  have hb : v.1.2 = 0 := by
    have he := congrArg Prod.snd (h x)
    change v.2 + (v.1.2 * 1) • x = v.2 at he
    rw [mul_one,add_eq_left] at he
    exact (smul_eq_zero.mp he).resolve_right hx
  have hz : v.2 = 0 := hr.nondeg.1 _ fun y => by
    have he := congrArg (fun w : Model F Z => w.1.1) (h y)
    simpa [shift_apply,move,hb] using he
  exact Prod.ext (Prod.ext (by simp [left]) (by simp [left,hb])) (by simp [left,hz])

include hr

theorem central_scalar (g : Omega R) (hg : g ∈ Subgroup.center (Omega R)) :
    ∃ c : F, c ≠ 0 ∧ ∀ v, g.val v = c • v := by
  have hm (a : Omega R) (v : Model F Z) : g.val (a.val v) = a.val (g.val v) := by
    rw [← mul_apply,← mul_apply,Subgroup.mem_center_iff.mp hg a]
  have he := fixed_by_shifts hr (v := g.val (left F Z))
    (fun x => by rw [← hm,shift_left])
  let c := (g.val (left F Z)).1.1
  change g.val (left F Z) = c • left F Z at he
  have hn : left F Z ≠ 0 := by simp [left]
  have hc : c ≠ 0 := fun hz => (map_ne_zero_iff _ g.val.injective).mpr hn
    (he.trans (by rw [hz,zero_smul]))
  let W := LinearMap.ker (g.val.toLinearMap - c • LinearMap.id)
  have hW (v : Model F Z) : v ∈ W ↔ g.val v = c • v := LinearMap.mem_ker.trans sub_eq_zero
  have hL := (hW _).mpr he
  have hs (a : Omega R) {v : Model F Z} (hv : v ∈ W) : a.val v ∈ W :=
    (hW _).mpr (by rw [hm,(hW _).mp hv,map_smul])
  obtain ⟨a,ha⟩ := move_to_chart hr _ hn
  have hp := as_point (a.val (left F Z)) (R := R) (by rw [preserve]; simp [left,form]) ha
  have hx := hs a hL
  rw [hp,W.smul_mem_iff ha] at hx
  have hy : right F Z ∈ W := by
    have h := hs (shift hr (-((a.val (left F Z)).1.2⁻¹ • (a.val (left F Z)).2))) hx
    rwa [shift_point,neg_add_cancel,point_zero] at h
  have ht : W = ⊤ := Levi.span_axes R W hL hy (fun z => by
    rw [← shift_right hr]
    exact hs _ hy)
  exact ⟨c,hc,fun v => (hW v).mp (ht.symm ▸ Submodule.mem_top)⟩

theorem central_fix (g : Omega R) (hg : g ∈ Subgroup.center (Omega R))
    (he : g.val (left F Z) = left F Z) : g = 1 := by
  obtain ⟨c,_,hc⟩ := central_scalar hr g hg
  have ht : c = 1 := by
    have h := congrArg (fun w : Model F Z => w.1.1) ((hc _).symm.trans he)
    simpa [left] using h
  exact Subtype.ext (LinearEquiv.ext fun v => (hc v).trans (by rw [ht,one_smul]; rfl))

theorem shift_projective {T : Type*} [Group T] (q : Omega R →* T)
    (hk : q.ker ≤ Subgroup.center (Omega R)) :
    Function.Injective (fun x => q (shift hr x)) := by
  intro x y he
  change q (shift hr x) = q (shift hr y) at he
  have hs : shift hr (x + -y) ∈ q.ker := by
    rw [MonoidHom.mem_ker,shift_add,shift_neg,map_mul,map_inv,he,mul_inv_cancel]
  exact eq_of_sub_eq_zero (by
    rw [sub_eq_add_neg]
    exact shift_injective hr ((central_fix hr _ (hk hs) (shift_left hr _)).trans
      (shift_zero hr).symm))

end GI.Height.OuterBudget.Quad
