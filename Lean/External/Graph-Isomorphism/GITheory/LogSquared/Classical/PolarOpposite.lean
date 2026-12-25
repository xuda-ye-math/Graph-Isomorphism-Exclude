module

public import GITheory.LogSquared.Classical.PolarRow
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Chart

@[expose] public section

/-!
# Opposite singular vectors in a fixed affine chart
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}
open GI.Height.OuterBudget.Quad
variable [Finite F] [Finite W] (P : Plane Q) (hq : Q.polarBilin.Nondegenerate)
    (hd : 7 ≤ Module.finrank F W)

omit [Finite F] [Finite W] in
theorem first_ne : P.u ≠ 0 := by
  intro h
  have he := P.dual
  rw [h,polar_zero_left] at he
  exact zero_ne_one he

theorem as_partner {z : W} {b : F} (hb : b ≠ 0) (hz : Q z = 0)
    (hp : polar Q P.u z = b) :
    ∃ c : P.rest, z = (slide P hq hd c).val (b • P.v) := by
  obtain ⟨x,rfl⟩ := P.coords.surjective z
  have he : x.1.2 = b := (P.second x).symm.trans hp
  have hs : form P.tail x = 0 := (P.value x).symm.trans hz
  refine ⟨x.1.2⁻¹ • x.2,?_⟩
  have ht := congrArg P.coords (as_point x hs (he.trans_ne hb))
  rw [map_smul,he] at ht
  rw [map_smul,slide_partner,← he]
  conv_lhs => rw [ht]
  rw [he]
  congr 1
  change (-P.tail (b⁻¹ • x.2)) • P.u + (1:F) • P.v + (b⁻¹ • x.2).val = _
  rw [one_smul,add_assoc,add_comm]
  rfl

include hq hd in
theorem opposite {b : F} (hb : b ≠ 0) :
    ∃ (g k : omegaGroup Q) (D : Plane Q) (c : D.rest) (v : P.rest),
      IsRow Q D.u c.val g ∧ IsRow Q P.u v.val k ∧
      g.val P.u = k.val (b • P.v) := by
  let D : Plane Q := ⟨P.v,P.u,P.right,P.left,(polar_comm Q _ _).trans P.dual⟩
  have ht := D.dimension
  obtain ⟨U⟩ := plane (Levi.radical (Levi.tail_nondeg D hq)) (by omega)
  let c : D.rest := U.u + (-b) • U.v
  have hc : Q c.val = -b := by
    change D.tail (U.u + (-b) • U.v) = _
    rw [QuadraticMap.map_add D.tail,QuadraticMap.map_smul D.tail,polar_smul_right,U.left,U.right,U.dual]
    simp
  let g := slide D hq hd c
  have he : g.val P.u = P.u + c.val + b • P.v := by
    have e := slide_partner D hq hd c
    rw [hc,neg_neg] at e
    exact e
  have hs : Q (g.val P.u) = 0 :=
    ((mem_group Q g.val).mp (Subgroup.commutator_le_self _ g.property) _).trans P.left
  have hp : polar Q P.u (g.val P.u) = b := by
    have hu : polar Q P.u c.val = 0 := ((D.mem_rest _).mp c.property).2
    rw [he,polar_add_right,polar_add_right,polar_self,P.left,hu,polar_smul_right,P.dual]
    simp
  obtain ⟨v,hv⟩ := as_partner P hq hd hb hs hp
  exact ⟨g,_,D,c,v,isRow_slide D hq hd c,isRow_slide P hq hd v,hv⟩

end GI.LogSquared.Classical.Polar
