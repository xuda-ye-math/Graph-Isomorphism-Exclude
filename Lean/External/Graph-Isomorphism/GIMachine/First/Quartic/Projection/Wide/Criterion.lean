module

public import GIReduce.Bound.Cyclic.Anchors
public import Mathlib.GroupTheory.Subgroup.Centralizer

@[expose] public section

/-!
# Testing an affine anchor without choosing a cyclic generator

A map `a ↦ x * a * y⁻¹` is the identity precisely when `x = y`
and `x` commutes with a generating list. Both tests reduce to
membership in the denominator of the current power quotient.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful GI.Position.WreathAction

theorem affine_identity {G : Type} [Group G] {A : Subgroup G} [A.Normal]
    (s : List G) (hs : listGroup s = A) {x y : G} (h : x*y⁻¹ ∈ A) :
    AffinePair.perm A h = 1 ↔ x = y ∧ ∀ g ∈ s, g*x = x*g := by
  constructor
  · intro he
    have hxy := (AffinePair.fixes_one A h).mp (by rw [he]; rfl)
    refine ⟨hxy,?_⟩
    intro g hg
    have ha : g ∈ A := hs.le (Subgroup.subset_closure hg)
    have hv := congrArg Subtype.val (Equiv.congr_fun he (⟨g,ha⟩ : A))
    change x * g * y⁻¹ = g at hv
    rw [← hxy,mul_inv_eq_iff_eq_mul] at hv
    exact hv.symm
  rintro ⟨rfl,he⟩
  have hc : x ∈ Subgroup.centralizer (A : Set G) := by
    rw [← hs,listGroup,Subgroup.centralizer_closure]
    exact Subgroup.mem_centralizer_iff.mpr he
  apply Equiv.ext
  intro z
  apply Subtype.ext
  change x * z.val * x⁻¹ = z.val
  exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hc _ z.property).symm

variable {d : ℕ} (J : TopBase d) (j : ℕ)

def commutes (x : J.cover.group) : Prop :=
  ∀ g ∈ J.cyclicLifts, (g*x)*(x*g)⁻¹ ∈ listGroup (J.relations j)

theorem affine_fixed (x y : J.cover.group)
    (h : (J.powerCover j).project x * ((J.powerCover j).project y)⁻¹ ∈ J.visible j) :
    AffinePair.perm (J.visible j) h = 1 ↔
      x*y⁻¹ ∈ listGroup (J.relations j) ∧ commutes J j x := by
  rw [affine_identity (J.images j) (J.images_exact j)]
  apply and_congr
  · exact ((J.powerCover j).project_eq_iff x y).trans (by
      rw [J.relations_exact]
      rfl)
  rw [TopBase.images,List.forall_mem_map]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro _
  let π := (J.transition j).comp J.cover.project
  change π g * π x = π x * π g ↔ _
  rw [← map_mul,← map_mul]
  exact ((J.powerCover j).project_eq_iff _ _).trans (by
    rw [J.relations_exact]
    rfl)

theorem anchor_iff (t : TopQuestion d) (hj : 0 < j) (i : Fin t.q)
    (g h : t.matching) :
    let R := t.affineDomain j hj
    let z := (g*h⁻¹).val
    R.action.act (R.anchor i) g = R.action.act (R.anchor i) h ↔
      z.1.outer i = i ∧
        (z.1.base i * (z.2.base i)⁻¹ ∈ listGroup (t.J.relations j) ∧
          commutes t.J j (z.1.base i)) := by
  let R := t.affineDomain j hj
  have eq : R.action.act (R.anchor i) g = R.action.act (R.anchor i) h ↔
      g*h⁻¹ ∈ R.action.stabilizer (R.anchor i) := by
    rw [RightAction.mem_stabilizer,RightAction.act_mul]
    exact eq_comm.trans (R.action.act_eq_iff (R.anchor i) (R.action.act (R.anchor i) g) h)
  refine eq.trans ?_
  rw [← R.exact i]
  change g*h⁻¹ ∈ idle (t.affineTarget j) i ↔ _
  rw [idle_iff]
  exact and_congr Iff.rfl (affine_fixed t.J j _ _ (t.local_difference j (g*h⁻¹) i))

end GI.RAM.QuarticProjection.Wide
