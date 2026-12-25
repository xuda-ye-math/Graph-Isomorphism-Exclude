module

public import GITheory.Group.Height.Alignment.Moves

@[expose] public section

/-!
# The expanded side on the independent cover

At any top value use one original lift and a compatible tuple in the
kernel. Conjugation by original lifts preserves compatibility. The
independent denominator is normal even in the full cover.
-/

namespace GI.Height.Alignment.Schedule

open Function GI.Faithful.Linked Subgroup

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] [Finite G]
    {P : Projection G Q I X} {Φ : ℝ} (s : Schedule P Φ)

noncomputable def compatible : Subgroup P.read.ker := s.links.expanded.comap (Copies.rows P)

noncomputable def removed : Subgroup P.read.ker := s.links.denominator.comap (Copies.rows P)

instance removed_normal : s.removed.Normal := normal_comap _

noncomputable def denominator : Subgroup P.hull := s.removed.map P.read.ker.subtype

theorem denominator_le : s.denominator ≤ P.read.ker := by
  rintro _ ⟨y,_,rfl⟩
  exact y.property

theorem denominator_iff (y : P.read.ker) : y.val ∈ s.denominator ↔ y ∈ s.removed := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact (Subtype.ext he : z = y) ▸ hz
  exact fun h => ⟨y,h,rfl⟩

instance denominator_normal : s.denominator.Normal := by
  constructor
  rintro _ ⟨y,hy,rfl⟩ g
  obtain ⟨a,ha⟩ := P.onto (P.read g)
  let u : P.read.ker := ⟨g*(P.lift a)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,P.read_lift,ha,mul_inv_cancel]⟩
  have hg : g = u.val * P.lift a := (inv_mul_cancel_right _ _).symm
  have h : MulAut.conjNormal (P.lift a) y ∈ s.removed := (s.denominator_move a y).mpr hy
  refine ⟨_,s.removed_normal.conj_mem _ h u,?_⟩
  change u.val * (P.lift a * y.val * (P.lift a)⁻¹) * u.val⁻¹ = g * y.val * g⁻¹
  rw [hg,mul_inv_rev u.val (P.lift a)]
  simp only [mul_assoc]

noncomputable def expanded : Subgroup P.hull where
  carrier := {g | ∃ a : G, ∃ y : P.read.ker, y ∈ s.compatible ∧ y.val * P.lift a = g}
  one_mem' := ⟨1,1,s.compatible.one_mem,by rw [map_one,coe_one,one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨a,x,hx,rfl⟩ ⟨b,y,hy,rfl⟩
    have h : MulAut.conjNormal (P.lift a) y ∈ s.compatible := (s.expanded_move a y).mpr hy
    refine ⟨a*b,_,s.compatible.mul_mem hx h,?_⟩
    rw [coe_mul,MulAut.conjNormal_apply,map_mul]
    group
  inv_mem' := by
    rintro _ ⟨a,y,hy,rfl⟩
    have h : MulAut.conjNormal (P.lift a⁻¹) y⁻¹ ∈ s.compatible :=
      (s.expanded_move a⁻¹ y⁻¹).mpr (s.compatible.inv_mem hy)
    refine ⟨a⁻¹,_,h,?_⟩
    rw [MulAut.conjNormal_apply,coe_inv,map_inv]
    group

theorem lift_le : P.lift.range ≤ s.expanded := by
  rintro _ ⟨g,rfl⟩
  exact ⟨g,1,s.compatible.one_mem,by rw [coe_one,one_mul]⟩

theorem prior_mem (x : P.top.ker) : P.prior x ∈ s.compatible :=
  s.links.original_le ⟨x,funext fun i => (Copies.prior P x i).symm⟩

theorem expanded_iff (y : P.read.ker) : y.val ∈ s.expanded ↔ y ∈ s.compatible := by
  constructor
  · rintro ⟨a,x,hx,he⟩
    have h := congrArg P.read he
    rw [map_mul,show P.read x.val = 1 from x.property,one_mul,P.read_lift] at h
    have ha : a ∈ P.top.ker := h.trans y.property
    have hh : x * P.prior ⟨a,ha⟩ = y := Subtype.ext he
    exact hh ▸ s.compatible.mul_mem hx (s.prior_mem ⟨a,ha⟩)
  exact fun hy => ⟨1,y,hy,by rw [map_one,mul_one]⟩

theorem expanded_top (q : Q) : ∃ g ∈ s.expanded, P.read g = q := by
  obtain ⟨a,rfl⟩ := P.onto q
  exact ⟨_,s.lift_le ⟨a,rfl⟩,rfl⟩

theorem intersection [Finite I] :
    s.expanded ⊓ s.denominator ≤ P.lift.range := by
  intro g hg
  let y : P.read.ker := ⟨g,s.denominator_le hg.2⟩
  have hv : Copies.rows P y ∈ s.links.expanded := (s.expanded_iff y).mp hg.1
  have hd : Copies.rows P y ∈ s.links.denominator := (s.denominator_iff y).mp hg.2
  obtain ⟨x,hx⟩ := Links.assemble hv hd
  have he : P.prior x = y := Copies.injective P (funext fun i => (Copies.prior P x i).trans (hx i))
  exact ⟨x.val,congrArg Subtype.val he⟩

theorem restore [Finite I] {g : P.hull} (hg : g ∈ s.expanded) :
    QuotientGroup.mk' s.denominator g ∈ P.lift.range.map (QuotientGroup.mk' s.denominator) ↔
      g ∈ P.lift.range := by
  refine ⟨?_,mem_map_of_mem _⟩
  rintro ⟨y,hy,he⟩
  have hd : g*y⁻¹ ∈ s.denominator := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' s.denominator _ = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  have hh := s.intersection (show g*y⁻¹ ∈ s.expanded ⊓ s.denominator from
    ⟨s.expanded.mul_mem hg (s.expanded.inv_mem (s.lift_le hy)),hd⟩)
  simpa using P.lift.range.mul_mem hh hy

end GI.Height.Alignment.Schedule
