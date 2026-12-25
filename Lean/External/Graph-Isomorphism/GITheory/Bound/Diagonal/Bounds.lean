module

public import GITheory.Bound.Diagonal.Linkage

@[expose] public section

/-!
# Sizes of the paired point action

Only the diagonal of a row is needed to control its square.
The paired permutation image is a section of the product of the
two side images. No class restriction on the cover is required.
-/

namespace GI.Faithful.Linked.Twin

variable {G Q : Type*} [Group G] [Group Q] {k n a d : ℕ} (B : Twin G Q k n)

theorem square_controlled (h : ∀ i, Nat.card (B.fiber i) ≤ a) : B.square.Controlled a := by
  intro i
  classical
  let e := Fintype.equivFin (B.fiber i)
  refine ⟨_,(Nat.card_eq_fintype_card.symm.le.trans (h i)),
    fun j => pair (e.symm j).val (e.symm j).val,?_⟩
  intro g _ he
  have hp (x : Fin n) (hx : x ∈ B.fiber i) :
      (B.side 0).act x g.val = x ∧ (B.side 1).act x g.val = x := by
    apply (B.transparent _ _).mp
    have hh := he (e ⟨x,hx⟩)
    simp only [e.symm_apply_apply] at hh
    exact hh
  exact (B.fixed_iff _ _).mpr ⟨fun _ hx => (hp _ hx).1,fun _ hx => (hp _ hx).2⟩

theorem square_class (h : ∀ r, GammaHat d (B.side r).toPerm.range) :
    GammaHat d B.square.points.toPerm.range := by
  let f := (B.side 0).toPerm.rangeRestrict.prod (B.side 1).toPerm.rangeRestrict
  let g := B.grid.toPerm
  have hk : f.rangeRestrict.ker ≤ g.rangeRestrict.ker := by
    rw [f.ker_rangeRestrict,g.ker_rangeRestrict]
    intro w hw
    have hz : f w = 1 := hw
    have h₀ : w ∈ (B.side 0).toPerm.ker := by
      rw [MonoidHom.mem_ker]
      exact congrArg (fun p : (B.side 0).toPerm.range × (B.side 1).toPerm.range => p.1.val) hz
    have h₁ : w ∈ (B.side 1).toPerm.ker := by
      rw [MonoidHom.mem_ker]
      exact congrArg (fun p : (B.side 0).toPerm.range × (B.side 1).toPerm.range => p.2.val) hz
    apply (B.grid.ker_iff_fixed _).mpr
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective z
    exact (B.grid_act _ _ _).trans (congrArg₂ pair
      (((B.side 0).ker_iff_fixed _).mp h₀ x) (((B.side 1).ker_iff_fixed _).mp h₁ y))
  let q : {r : G →* g.range // f.rangeRestrict.ker ≤ r.ker} := ⟨g.rangeRestrict,hk⟩
  apply GammaHat.of_surjective (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective q) _
    ((Wreath.product_class (h 0) (h 1)).subgroup f.range)
  intro z
  obtain ⟨w,rfl⟩ := g.rangeRestrict_surjective z
  exact ⟨f.rangeRestrict w,f.rangeRestrict.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv f.rangeRestrict_surjective) q w⟩

end GI.Faithful.Linked.Twin
