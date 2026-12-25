module

public import GIE.Scalars.Origin
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Inner

@[expose] public section

/-! # From individual periods to the exact scalar image using a cyclic generator -/

noncomputable section
namespace GIE.Scalars

open GI GI.FiniteAlgebra Equiv
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable {p b : ℕ} [Fact p.Prime]

open GI.Vector.Source Module
variable {D W : Type} [Group D] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) D W}

theorem index_exact [Finite G] [Finite K] (S : Origin G ρ)
    (π : G →* Perm (Fin b)) (hπ : Function.Injective π)
    (H : Subgroup D) (A : W →+ V) (nz : ∃ v, A v ≠ 0)
    (scale : ∀ g ∈ H, ∃ c : Kˣ, ∀ v, A (ρ.act g v) = (c : K) • A v) :
    ∃ J : Subgroup D, J.index ≤ b*b * H.index ∧ ∀ g ∈ J, ∀ v, A (ρ.act g v) = A v := by
  choose c hc using fun g : H => scale g.val g.property
  obtain ⟨w,hw⟩ := nz
  have eqn (x y : H) : c (x*y) = c x * c y := by
    apply Units.ext
    apply smul_left_injective K hw
    change (c (x*y) : K) • A w = ((c x * c y : Kˣ) : K) • A w
    rw [← hc,Subgroup.coe_mul,ρ.act_mul,hc,hc,Units.val_mul,mul_smul,smul_comm]
  let χ := MonoidHom.mk' c eqn
  refine ⟨χ.ker.map H.subtype,?_,?_⟩
  · rw [Subgroup.index_map_subtype,Subgroup.index_ker]
    apply Nat.mul_le_mul_right
    obtain ⟨z,hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := χ.range)
    obtain ⟨a,ha⟩ := z.property
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hw
    obtain ⟨j,hj,hb,he⟩ := period_on_origin S π hπ a.val
      (fun v => f (A v)) (fun x y => by rw [map_add,map_add]) ⟨w,hf ▸ one_ne_zero⟩
      (c a).val (fun v => by rw [hc,map_smul,smul_eq_mul])
    have e : z^j = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow,Subgroup.coe_one,← ha]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      exact he
    exact hz ▸ (Nat.le_of_dvd hj (orderOf_dvd_of_pow_eq_one e)).trans hb
  · rintro _ ⟨g,hg,rfl⟩ v
    have e : c g = 1 := MonoidHom.mem_ker.mp hg
    exact (hc g v).trans (by rw [e,Units.val_one,one_smul])

end GIE.Scalars
