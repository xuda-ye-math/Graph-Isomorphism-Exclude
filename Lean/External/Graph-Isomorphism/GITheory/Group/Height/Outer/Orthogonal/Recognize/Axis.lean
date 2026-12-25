module

public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Translation
public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Stable
public import GITheory.Group.Height.Outer.Orthogonal.Translations
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Axis

@[expose] public section

/-!
# The first flag kernel is the translation group
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z] {R : QuadraticForm F Z}

abbrev line (F Z : Type*) [Field F] [AddCommGroup Z] [Module F Z] :=
  Submodule.span F {left F Z}

theorem respects (R : QuadraticForm F Z) : Respects (modelQ R) (Omega R) :=
  fun g x => preserve g x

theorem perp_line (R : QuadraticForm F Z) (v : Model F Z) :
    v ∈ perp (modelQ R) (line F Z) ↔ v.1.2 = 0 := by
  constructor
  · intro hv
    exact (left_pair R v).symm.trans
      (mem_perp.mp hv _ (Submodule.subset_span (Set.mem_singleton _)))
  intro hv
  apply mem_perp.mpr
  intro x hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [polar_smul_left,left_pair,hv,smul_zero]

theorem line_iff (v : Model F Z) : v ∈ line F Z ↔ v.1.2 = 0 ∧ v.2 = 0 := by
  rw [line,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,rfl⟩
    simp [left]
  rintro ⟨h,h'⟩
  exact ⟨v.1.1,Prod.ext (Prod.ext (by simp [left]) (by simp [left,h])) (by simp [left,h'])⟩

theorem stable_axis (R : QuadraticForm F Z) : Stable (axis R) (line F Z) := by
  intro g hg v hv
  obtain ⟨c,_,hc⟩ := (mem_axis g).mp hg
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul,hc,smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

variable [Finite F] [Finite Z] (hr : Regular R)

theorem mem_translations (g : Omega R) :
    g ∈ H hr ↔ g.val (left F Z) = left F Z ∧
      ∀ x : Model F Z, x.1.2 = 0 → (g.val x).2 = x.2 := by
  rw [mem_H]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨shift_left hr u,fun x hx => by simp [shift_apply,move,hx]⟩
  exact fun h => ⟨_,Subtype.ext (as_shear h.1 h.2).symm⟩

theorem line_flag : flag (Omega R) (modelQ R) (line F Z) = H hr := by
  apply Subgroup.ext
  intro g
  rw [mem_translations]
  change Lowers _ _ g ↔ _
  constructor
  · intro h
    refine ⟨h.fixed _ (Submodule.subset_span (Set.mem_singleton _)),fun v hv => ?_⟩
    exact sub_eq_zero.mp ((line_iff _).mp (h.lower v ((perp_line R v).mpr hv))).2
  rintro ⟨he,hx⟩
  refine ⟨fun v hv => ?_,fun v hv => ?_,fun v => ?_⟩
  · obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul,he]
  · exact (line_iff _).mpr ⟨sub_eq_zero.mpr (second he v),
      sub_eq_zero.mpr (hx v ((perp_line R v).mp hv))⟩
  exact (perp_line R _).mpr (sub_eq_zero.mpr (second he v))

theorem axis_normalizes : axis R ≤ Subgroup.normalizer (H hr : Set (Omega R)) := by
  rw [← line_flag]
  exact (stable_axis R).normalizes (respects R)

end GI.Height.OuterBudget.Quad.Recognize
