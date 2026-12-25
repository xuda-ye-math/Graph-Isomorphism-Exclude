module

public import GITheory.Group.Height.Giant.Selection
public import GITheory.Group.Height.Large
public import GITheory.Group.Semisimple.CentralProjection

@[expose] public section

/-!
# Central steps below a simple factor

The minimal normal lift is perfect. Its center lies in the kernel
of its simple quotient, and removing the center cannot be followed
by a second central step.
-/

namespace GI.Height.Giant

open Subgroup ChiefStep

universe u

variable {G H : Type u} [Group G] [Group H] {A B : Subgroup G} [A.Normal] [B.Normal]

theorem Lift.perfect (h : Lift A B) [Group.IsPerfect (sectionGroup A B)] :
    Group.IsPerfect B := by
  have he : ⁅B,B⁆ = B := by
    rcases (commutator_le_self B).eq_or_lt with he|hl
    · exact he
    have hk := h.proper _ inferInstance hl
    have hz : ⁅B,B⁆.map (QuotientGroup.mk' A) = ⊥ :=
      (Subgroup.map_eq_bot_iff _).mpr (hk.trans (QuotientGroup.ker_mk' A).ge)
    rw [Subgroup.map_commutator] at hz
    have hb : sectionGroup A B = ⊥ := (commutator_eq_self (H := sectionGroup A B)).symm.trans hz
    exact (h.strict.not_ge ((Subgroup.map_eq_bot_iff _).mp hb |>.trans (QuotientGroup.ker_mk' A).le)).elim
  refine ⟨Subgroup.map_injective B.subtype_injective ?_⟩
  rw [map_commutator_eq,range_subtype,he,Subgroup.map_top,range_subtype]

theorem Lift.center_le (h : Lift A B) [IsSimpleGroup (sectionGroup A B)]
    [Group.IsPerfect (sectionGroup A B)] : Large.central B ≤ A := by
  apply h.proper _ inferInstance
  apply lt_of_le_not_ge (show Large.central B ≤ B from inf_le_left)
  intro he
  have : Group.IsPerfect B := h.perfect
  have : Nontrivial B := B.nontrivial_iff_ne_bot.mpr (ne_bot_of_gt h.strict)
  have : IsMulCommutative B := isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (mem_centralizer_iff.mp (he y.property).2 _ x.property)
  exact Group.IsPerfect.not_isSolvable B inferInstance

theorem quotient_centerless [Group.IsPerfect G] (p : G →* H)
    (hp : Function.Surjective p) (he : p.ker = center G) : center H = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := hp y
  have hc : MulAut.conj x = 1 := by
    apply CentralProjection.automorphism_ext p he.le
    intro z
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,← mem_center_iff.mp hy (p z)]
    simp
  apply mem_bot.mpr
  apply MonoidHom.mem_ker.mp
  rw [he,mem_center_iff]
  intro z
  have h := congrArg (fun e : MulAut G => e z) hc
  exact (mul_inv_eq_iff_eq_mul.mp (show x*z*x⁻¹ = z from h)).symm

theorem Lift.no_consecutive (h : Lift A B) [Group.IsPerfect (sectionGroup A B)] :
    Large.central (sectionGroup (Large.central B) B) = ⊥ := by
  let Z := Large.central B
  let p := (QuotientGroup.mk' Z).subgroupMap B
  have : Group.IsPerfect B := h.perfect
  have hk : p.ker = center B := by
    ext x
    have hx : x ∈ p.ker ↔ x.val ∈ Z := by
      rw [← QuotientGroup.eq_one_iff x.val,MonoidHom.mem_ker]
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [hx,mem_center_iff]
    exact ⟨fun h y => Subtype.ext (mem_centralizer_iff.mp h.2 _ y.property),
      fun h => ⟨x.property,mem_centralizer_iff.mpr fun y hy => congrArg Subtype.val (h ⟨y,hy⟩)⟩⟩
  have hc := quotient_centerless p ((QuotientGroup.mk' Z).subgroupMap_surjective B) hk
  apply bot_unique
  intro x hx
  have he : (⟨x,hx.1⟩ : sectionGroup Z B) ∈ center (sectionGroup Z B) :=
    mem_center_iff.mpr fun y => Subtype.ext (mem_centralizer_iff.mp hx.2 _ y.property)
  rw [hc,mem_bot] at he
  exact mem_bot.mpr (congrArg Subtype.val he)

end GI.Height.Giant


