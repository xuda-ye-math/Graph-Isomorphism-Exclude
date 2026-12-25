module

public import GITheory.Group.Height.Alignment.Rows

@[expose] public section

/-!
# Conjugation on independent row copies

A lift in the original side gives an intertwining isomorphism of all
row quotients. Consequently stable original height budgets suffice to
transport the expansion conditions on the existing cover.
-/

namespace GI.Height.Alignment

open Function GI.Faithful.Linked Subgroup

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] (P : Projection G Q I X)

namespace Copies

theorem patch_move (g : P.hull) (i : I) :
    (P.patch i).range.map ((MulAut.conjNormal g : P.read.ker ≃* P.read.ker) : P.read.ker →* P.read.ker) =
      (P.patch (P.rows (P.read g) i)).range := by
  apply le_antisymm
  · rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,P.patch_conj i g y⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨z,rfl⟩ := (MulAut.conjNormal g : MulAut P.read.ker).surjective y
  exact ⟨_,⟨z,rfl⟩,(P.patch_conj i g z).symm⟩

noncomputable def move (g : P.hull) (i : I) :
    P.original.Factor i ≃* P.original.Factor (P.rows (P.read g) i) :=
  (patch P i).trans (((MulAut.conjNormal g).subgroupMap _).trans
    ((MulEquiv.subgroupCongr (patch_move P g i)).trans (patch P _).symm))

theorem move_rows (g : P.hull) (y : P.read.ker) (i : I) :
    rows P (MulAut.conjNormal g y) (P.rows (P.read g) i) = move P g i (rows P y i) := by
  apply (patch P _).injective
  rw [patch_rows,move,MulEquiv.trans_apply,MulEquiv.trans_apply,MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply,patch_rows]
  exact Subtype.ext (P.patch_conj i g y)

omit [DecidableEq I] in
theorem move_prior (g : G) (x : P.top.ker) :
    P.prior (MulAut.conjNormal g x) = MulAut.conjNormal (P.lift g) (P.prior x) := by
  apply Subtype.ext
  change P.lift (g*x.val*g⁻¹) = P.lift g * P.lift x.val * (P.lift g)⁻¹
  rw [map_mul,map_mul,map_inv]

theorem move_original (g : G) (x : P.top.ker) (i : I) :
    P.original.coordinate (P.rows (P.top g) i) (MulAut.conjNormal g x) =
      move P (P.lift g) i (P.original.coordinate i x) := by
  have hh := move_rows P (P.lift g) (P.prior x) i
  rw [← move_prior,prior,prior] at hh
  exact hh

end Copies

variable [Finite G]

structure Schedule (P : Projection G Q I X) (Φ : ℝ) where
  level : I → ℕ
  stable : ∀ q i, level i = level (P.rows q i)
  budget : ∀ i, Available (P.original.Factor i) (level i) Φ

namespace Schedule

variable {P} {Φ : ℝ} (s : Schedule P Φ)

noncomputable def links : Links P.original.top.ker P.original.Factor :=
  Links.choose P.original.coordinate (fun i => QuotientGroup.mk'_surjective (P.original.null i)) s.budget

omit [DecidableEq I] in
theorem cut_eq (i : I) : s.links.W i = cut (P.original.Factor i) (s.level i) Φ :=
  Links.choose_W _ _ _ i

omit [DecidableEq I] in
theorem cost (i : I) : (s.links.block i).Cost Φ :=
  Links.choose_cost _ _ _ i

omit [DecidableEq I] in
theorem child_cost (i : I) (hn : Nontrivial (s.links.Child i)) :
    potential (s.links.Child i) + 1/64 ≤ Φ := s.links.child_cost s.cost i hn

noncomputable def transport (g : G) : s.links.Transport s.links :=
  Links.chooseTransport P.original.coordinate (fun i => QuotientGroup.mk'_surjective (P.original.null i))
    P.original.coordinate (fun i => QuotientGroup.mk'_surjective (P.original.null i)) s.budget s.budget
    (MulAut.conjNormal g) (P.rows (P.top g)) (Copies.move P (P.lift g))
    (fun i x => Copies.move_original P g x i) (s.stable _)

theorem selected (q : Q) (i : I) : s.links.Selected (P.rows q i) ↔ s.links.Selected i := by
  obtain ⟨g,rfl⟩ := P.onto q
  exact (s.transport g).selected i

theorem expanded_move (g : G) (y : P.read.ker) :
    Copies.rows P (MulAut.conjNormal (P.lift g) y) ∈ s.links.expanded ↔
      Copies.rows P y ∈ s.links.expanded :=
  (s.transport g).expanded (Copies.move_rows P (P.lift g) y)

theorem denominator_move (g : G) (y : P.read.ker) :
    Copies.rows P (MulAut.conjNormal (P.lift g) y) ∈ s.links.denominator ↔
      Copies.rows P y ∈ s.links.denominator :=
  (s.transport g).denominator (Copies.move_rows P (P.lift g) y)

end Schedule
end GI.Height.Alignment
