module

public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Commute

@[expose] public section

/-!
# The line or maximal split alternatives
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z] {R : QuadraticForm F Z}

variable [Finite F] [Finite Z] {D E : Submodule F (Model F Z)} (hr : Regular R)

include hr in
theorem double_perp (D : Submodule F (Model F Z)) :
    perp (modelQ R) (perp (modelQ R) D) = D := by
  let _ := Module.Finite.of_finite (R := F) (M := Model F Z)
  exact LinearMap.BilinForm.orthogonal_orthogonal (modelQ_nondeg hr)
    (fun x y h => by rwa [polarBilin_apply_apply,polar_comm,← polarBilin_apply_apply]) D

include hr in
theorem line_or_full (hd : ∀ x ∈ D, modelQ R x = 0) (he : left F Z ∈ D)
    (hc : ∀ g ∈ flag (Omega R) (modelQ R) D, ∀ k ∈ flag (Omega R) (modelQ R) D,
      g*k = k*g) :
    D = line F Z ∨ Full (modelQ R) D := by
  by_cases hl : D ≤ line F Z
  · exact Or.inl (le_antisymm hl ((Submodule.span_singleton_le_iff_mem _ _).mpr he))
  obtain ⟨f,hf,hn⟩ := Set.not_subset.mp
    (show ¬ (D : Set (Model F Z)) ⊆ line F Z from hl)
  refine Or.inr ⟨hd,fun v hv => ?_⟩
  have hv' : v ∈ perp (modelQ R) D :=
    mem_perp.mpr fun x hx => by rw [polar_comm]; exact hv x hx
  rw [← double_perp hr D]
  apply mem_perp.mpr
  intro u hu
  obtain ⟨g,hg⟩ := exists_slide hr _ _ (hd _ he) (mem_perp.mp hu _ he)
  obtain ⟨k,hk⟩ := exists_slide hr _ _ (hd _ hf) (mem_perp.mp hv' _ hf)
  have h := hg.commute hk hd he hf hu hv'
    (hc g (hg.in_flag hd he hu) k (hk.in_flag hd hf hv')) (right F Z)
  rw [left_pair,show (right F Z).1.2 = 1 from rfl,one_smul] at h
  exact (smul_eq_zero.mp h).resolve_right fun hh =>
    hn (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp hh).symm⟩)

include hr in
theorem linked_of_stable (hd : ∀ x ∈ D, modelQ R x = 0)
    (hs : Stable (flag (Omega R) (modelQ R) D) E) :
    Linked (modelQ R) D E := by
  intro u hu v hv x hx
  obtain ⟨g,hg⟩ := exists_slide hr _ _ (hd _ hu) (orth hd hu hv)
  have hp : v ∈ perp (modelQ R) D := mem_perp.mpr fun _ hw => orth hd hw hv
  have he := E.sub_mem (hs g (hg.in_flag hd hu hp) x hx) hx
  rwa [hg x,hd v hv,mul_zero,add_zero,sub_right_comm,add_sub_cancel_left,
    polar_comm (modelQ R) u x,polar_comm (modelQ R) v x] at he

variable {V : Type*} [AddCommGroup V] [Module F V]

omit [Finite F] in
theorem Full.flag_fixed {Q : QuadraticForm F V} {G : Subgroup (V ≃ₗ[F] V)}
    {A : Submodule F V} (ha : Full Q A) (h : Respects Q G) (g : G)
    (hg : ∀ x ∈ A, g.val x = x) : g ∈ flag G Q A := by
  have hs (x : V) : g.val x - x ∈ perp Q A := by
    apply mem_perp.mpr
    intro y hy
    have he := h.pair g y x
    rw [hg y hy] at he
    rw [polar_sub_right,he,sub_self]
  exact (show Lowers Q A g from ⟨hg,fun x _ => ha.complete _ fun y hy => by
    rw [polar_comm]; exact mem_perp.mp (hs x) y hy,hs⟩)

end GI.Height.OuterBudget.Quad.Recognize
