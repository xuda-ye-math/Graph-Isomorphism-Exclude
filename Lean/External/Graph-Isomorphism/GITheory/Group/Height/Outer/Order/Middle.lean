module

public import GITheory.Group.Height.Outer.Order.Plane
public import GITheory.Group.Height.Outer.PSU.Quotient.Inner

@[expose] public section

/-!
# Counting the middle isometries of a unitary pair

Once the hyperbolic plane is fixed there are two possible actions on the
last coefficient. In the kernel of this action the determinant of the
extended isometry determines its outer class.
-/

namespace GI.Height.OuterBudget.Unitary

open GI.Simple

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    (q : SU ι F →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (SU ι F))
    {u δ : F} (hu : star u ≠ u) (hd : δ ≠ 0) (hs : star δ = -δ)

section

variable [Finite F] (a : pair q δ hd hs)
    (ha : PlaneFixed q hd hs a.val) (ht : (translations q).map a.val.toMonoidHom = translations q)

include hk hu ha ht

theorem plane_oriented : Oriented q a.val := by
  obtain ⟨hr,hw,htor⟩ := ha
  obtain ⟨A,D,hi,hf,hm,he⟩ := coordinates hu q hk a.val ht hr htor
  exact oriented_of_law hu hd hs q hk a.val ht (chart_law hu q hk hd hs a hw hi hf hm he) he

theorem plane_isometric (hc : a.val ∈ fixesCoefficient q) : ∃ g, ActsBy q a.val g := by
  obtain ⟨hr,_,htor⟩ := ha
  obtain ⟨A,D,hi,_,hm,he⟩ := coordinates hu q hk a.val ht hr htor
  have hz (x) : D x = 0 := by
    obtain ⟨z,hx⟩ := exists_admissible hu x
    obtain ⟨k,hk'⟩ := he x z hx
    have hh := hc (q (shift x z hx))
    rw [hk',coefficient_shift hu q hk,coefficient_shift hu q hk,add_eq_left] at hh
    exact hh
  obtain ⟨g,hg,hb⟩ := isometry_of_defect A D hi hm hz
  refine ⟨g,hb,?_⟩
  intro x z h
  obtain ⟨k,hk'⟩ := he x z h
  have h' : Admissible (g x) z := by rw [Admissible,hb]; exact h
  exact ⟨h',hk'.trans (congrArg q (shift_eq_iff.mpr ⟨(hg _).symm,by rw [hz,add_zero]⟩))⟩

end

theorem orientation_index {G : Type*} [Group G] (f : G →* MulAut T)
    (ho : ∀ a, Oriented q (f a)) : ((fixesCoefficient q).comap f).index ≤ 2 := by
  classical
  rw [show 2 = Nat.card Bool by simp]
  apply OuterOrder.index_labels _ (fun a => decide (f a ∈ fixesCoefficient q))
  intro a b he
  have he' : f a ∈ fixesCoefficient q ↔ f b ∈ fixesCoefficient q :=
    by simpa using he
  rw [Subgroup.mem_comap,map_mul,map_inv]
  by_cases ha : f a ∈ fixesCoefficient q
  · exact (fixesCoefficient q).mul_mem ((fixesCoefficient q).inv_mem ha) (he'.mp ha)
  have ha' := (ho a).resolve_left ha
  have hb' := (ho b).resolve_left (mt he'.mpr ha)
  intro t
  apply star_injective
  apply neg_injective
  rw [← ha',← hb',← MulAut.mul_apply,mul_inv_cancel_left]

include hq hk hu in
theorem same_determinant [IsSimpleGroup T] {a b : MulAut T}
    {g f : (ι → F) ≃ₗ[F] (ι → F)} (ha : ActsBy q a g) (hb : ActsBy q b f)
    (hwa : a (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs))
    (hwb : b (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs))
    (he : LinearEquiv.det (block g) = LinearEquiv.det (block f)) :
    QuotientGroup.mk' (inner T) a = QuotientGroup.mk' (inner T) b := by
  have hc : g * f⁻¹ ∈ ClassicalGroup.isometries B :=
    (ClassicalGroup.isometries B).mul_mem ha.1 ((ClassicalGroup.isometries B).inv_mem hb.1)
  have hd' : LinearEquiv.det (block (g * f⁻¹)) = 1 := by
    rw [map_mul,map_inv,map_mul,map_inv,he,mul_inv_cancel]
  let s : SU ι F := ⟨block (g * f⁻¹),(mem_SU _).mpr ⟨block_form _ hc,hd'⟩⟩
  have h : MulAut.conj (q s) * b = a := by
    apply aut_ext q hq hk hu hd hs
    · intro x z hx
      obtain ⟨k,hk'⟩ := hb.2 x z hx
      obtain ⟨l,hl⟩ := ha.2 x z hx
      have hgf : (g * f⁻¹) (f x) = g x := by rw [← mul_apply_eq_comp,inv_mul_cancel_right]
      have h' : Admissible ((g * f⁻¹) (f x)) z := by rw [hgf]; exact l
      rw [MulAut.mul_apply,hk',MulAut.conj_apply,← map_inv,← map_mul,← map_mul,
        block_shift hc s rfl _ _ k h',hl]
      exact congrArg q (shift_eq_iff.mpr ⟨hgf,rfl⟩)
    rw [MulAut.mul_apply,hwb,hwa,MulAut.conj_apply,← map_inv,← map_mul,← map_mul,
      block_weyl s (a := g * f⁻¹) rfl]
  have h1 : QuotientGroup.mk' (inner T) (MulAut.conj (q s)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨q s,rfl⟩
  rw [← h,map_mul,h1,one_mul]

end GI.Height.OuterBudget.Unitary
