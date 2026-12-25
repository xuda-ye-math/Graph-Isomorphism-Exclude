module

public import GITheory.Group.Height.Alignment.Classes

@[expose] public section

/-!
# One original parameter per linked class

Any original lift of the full value at the root determines all the
main values on its linked rows. This gives a criterion at an arbitrary
top value by taking the discrepancy on the source side.
-/

namespace GI.Height.Alignment

open Function GI.Faithful.Linked Subgroup

namespace Links

variable {K I : Type} [Group K] {A : I → Type} [∀ i, Group (A i)] {L : Links K A}
    {v : ∀ i, A i}

theorem determines (hv : v ∈ L.expanded) (i : I) (x : K) (hx : L.row i x = v i)
    (j : I) (hj : L.Related i j) : L.main j x = mainMap (L.W j) (v j) := by
  rcases hj with rfl|⟨h,he⟩
  · exact congrArg (mainMap _) hx
  obtain ⟨y,hy,hy'⟩ := hv i h j he.symm
  exact (agree he.symm x y ((congrArg (mainMap _) hx).trans hy.symm)).trans hy'

theorem parameters :
    v ∈ L.expanded ↔ ∀ i, ∃ x : K, L.row i x = v i ∧
      ∀ j, L.Related i j → L.main j x = mainMap (L.W j) (v j) := by
  constructor
  · intro hv i
    obtain ⟨x,hx⟩ := L.onto i (v i)
    exact ⟨x,hx,determines hv i x hx⟩
  intro h i hi j he
  obtain ⟨x,hx,hy⟩ := h i
  exact ⟨x,congrArg (mainMap _) hx,hy j (.inr ⟨hi,he.symm⟩)⟩

end Links

namespace Copies

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] (P : Projection G Q I X)
    (g : P.hull) (a : G) (ha : P.top a = P.read g)

def discrepancy (ha : P.top a = P.read g) : P.read.ker :=
  ⟨(P.lift a)⁻¹*g,by rw [MonoidHom.mem_ker,map_mul,map_inv,P.read_lift,ha,inv_mul_cancel]⟩

theorem discrepancy_root (i : I) :
    rows P (discrepancy P g a ha) i = 1 ↔
      ∀ z, P.owner z = i → P.points a z = P.value g z := by
  rw [← (patch P i).injective.eq_iff,patch_rows,map_one,Subtype.ext_iff]
  change P.patch i (discrepancy P g a ha) = 1 ↔ _
  rw [P.patch_one]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  change P.value ((P.lift a)⁻¹*g) z = z ↔ _
  rw [map_mul,map_inv,P.value_lift,Equiv.Perm.mul_apply]
  exact (P.points a).symm_apply_eq.trans eq_comm

omit [DecidableEq I] in
theorem next (x : P.top.ker) :
    discrepancy P g (a*x.val) (by rw [map_mul,ha,show P.top x.val = 1 from x.property,mul_one]) =
      (P.prior x)⁻¹ * discrepancy P g a ha := by
  apply Subtype.ext
  change (P.lift (a*x.val))⁻¹*g = (P.lift x.val)⁻¹ * ((P.lift a)⁻¹*g)
  rw [map_mul,mul_inv_rev,mul_assoc]

omit [DecidableEq I] in
theorem difference (b : G) (hb : P.top b = P.read g) :
    ∃ x : P.top.ker,
      discrepancy P g b hb = (P.prior x)⁻¹ * discrepancy P g a ha := by
  let x : P.top.ker := ⟨a⁻¹*b,by rw [MonoidHom.mem_ker,map_mul,map_inv,ha,hb,inv_mul_cancel]⟩
  refine ⟨x,?_⟩
  apply Subtype.ext
  change (P.lift b)⁻¹*g = (P.lift (a⁻¹*b))⁻¹ * ((P.lift a)⁻¹*g)
  rw [map_mul,map_inv]
  group

end Copies

namespace Schedule

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] [Finite G]
    {P : Projection G Q I X} {Φ : ℝ} (s : Schedule P Φ) (g : P.hull)

theorem discrepancy_iff (a : G) (ha : P.top a = P.read g) :
    g ∈ s.expanded ↔ Copies.rows P (Copies.discrepancy P g a ha) ∈ s.links.expanded := by
  change g ∈ s.expanded ↔ Copies.discrepancy P g a ha ∈ s.compatible
  rw [← s.expanded_iff]
  have hh : P.lift a ∈ s.expanded := s.lift_le ⟨a,rfl⟩
  exact ⟨fun h => s.expanded.mul_mem (s.expanded.inv_mem hh) h,
    fun h => by simpa [Copies.discrepancy] using s.expanded.mul_mem hh h⟩

def Valid (i : I) (a : G) (ha : P.top a = P.read g) : Prop :=
  (∀ z, P.owner z = i → P.points a z = P.value g z) ∧
    ∀ j, s.links.Related i j →
      mainMap (s.links.W j) (Copies.rows P (Copies.discrepancy P g a ha) j) = 1

private theorem valid_iff (i : I) (a : G) (ha : P.top a = P.read g)
    (b : G) (hb : P.top b = P.read g) (x : P.top.ker)
    (he : Copies.discrepancy P g b hb = (P.prior x)⁻¹ * Copies.discrepancy P g a ha) :
    s.Valid g i b hb ↔
      s.links.row i x = Copies.rows P (Copies.discrepancy P g a ha) i ∧
        ∀ j, s.links.Related i j → s.links.main j x =
          mainMap (s.links.W j) (Copies.rows P (Copies.discrepancy P g a ha) j) := by
  rw [Valid,← Copies.discrepancy_root P g b hb i,he,map_mul,map_inv,Pi.mul_apply,
    Pi.inv_apply,Copies.prior,inv_mul_eq_one]
  apply and_congr Iff.rfl
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [Pi.mul_apply,Pi.inv_apply,Copies.prior,map_mul,map_inv,inv_mul_eq_one]
  rfl

theorem parameters :
    g ∈ s.expanded ↔ ∀ i, ∃ (a : G) (ha : P.top a = P.read g), s.Valid g i a ha := by
  obtain ⟨a,ha⟩ := P.onto (P.read g)
  rw [s.discrepancy_iff g a ha,Links.parameters]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨x,hx⟩
    have he := Copies.next P g a ha x
    exact ⟨_,_,(s.valid_iff g i a ha _ _ x he).mpr hx⟩
  rintro ⟨b,hb,hv⟩
  obtain ⟨x,hx⟩ := Copies.difference P g a ha b hb
  exact ⟨x,(s.valid_iff g i a ha b hb x hx).mp hv⟩

theorem determines (hg : g ∈ s.expanded) (i : I) (a : G) (ha : P.top a = P.read g)
    (hr : ∀ z, P.owner z = i → P.points a z = P.value g z) : s.Valid g i a ha := by
  have hv := (s.discrepancy_iff g a ha).mp hg
  have he := (Copies.discrepancy_root P g a ha i).mpr hr
  refine ⟨hr,fun j hj => ?_⟩
  exact (Links.determines hv i 1 ((map_one _).trans he.symm) j hj).symm.trans (map_one _)

end Schedule
end GI.Height.Alignment
