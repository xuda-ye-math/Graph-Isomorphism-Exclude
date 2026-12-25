module

public import GITheory.Group.Height.Outer.Orthogonal.Field.Inner
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Action

@[expose] public section

/-!
# Transporting inner actions through a stabilizer

The inner automorphisms in the ordered stabilizer act by linear
similarities. Normality transports this constraint through any member
of the stabilizer, in particular for the square scalar torus.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))

include hq

theorem linear_of_inner (a : pair hr q) (ha : a.val ∈ inner T) :
    ∃ L : Z ≃ₗ[F] Z, (∃ t : F, t ≠ 0 ∧ ∀ x, R (L x) = t^2 * R x) ∧
      ∀ x, coord hr q hk a x = L x := by
  obtain ⟨t,ht⟩ := ha
  obtain ⟨g,rfl⟩ := hq t
  obtain ⟨hl,hb⟩ := (conj_pair_iff hr q hk g).mp (ht.symm ▸ a.property)
  obtain ⟨L,hm,hL⟩ := axis_action hr g hl hb
  refine ⟨L,hm,fun x => ?_⟩
  apply shift_projective hr q hk
  change q (shift hr _) = q (shift hr _)
  rw [← on_shift,← ht,MulAut.conj_apply,← hL,map_mul,map_mul,map_inv]

theorem transport_inner (a b : pair hr q) (hb : b.val ∈ inner T) :
    ∃ L : Z ≃ₗ[F] Z, (∃ t : F, t ≠ 0 ∧ ∀ x, R (L x) = t^2 * R x) ∧
      ∀ x, L (coord hr q hk a x) = coord hr q hk a (coord hr q hk b x) := by
  have hc : (a*b*a⁻¹).val ∈ inner T := (inner_normal T).conj_mem _ hb a.val
  obtain ⟨L,hm,hL⟩ := linear_of_inner hr q hq hk _ hc
  refine ⟨L,hm,fun x => ?_⟩
  rw [← hL,coord_mul,coord_mul,coord_inv,AddEquiv.symm_apply_apply]

theorem transport_block (a : pair hr q) (g : Z ≃ₗ[F] Z) (hg : g ∈ ⁅group R,group R⁆) :
    ∃ M : Z ≃ₗ[F] Z, ∀ x, g (coord hr q hk a x) = coord hr q hk a (M x) := by
  obtain ⟨b,hb,he⟩ := block_action hr q hk g hg
  obtain ⟨M,_,hm⟩ := transport_inner hr q hq hk a⁻¹ b hb
  refine ⟨M,fun x => ?_⟩
  have hw := hm (coord hr q hk a x)
  rw [he,coord_inv,coord_inv,AddEquiv.symm_apply_apply] at hw
  rw [hw,AddEquiv.apply_symm_apply]

theorem transport_square (a : pair hr q) (c : F) (hc : c ≠ 0) :
    ∃ L : Z ≃ₗ[F] Z, (∃ t : F, t ≠ 0 ∧ ∀ x, R (L x) = t^2 * R x) ∧
      ∀ x, L (coord hr q hk a x) = coord hr q hk a ((c^2) • x) := by
  obtain ⟨b,hb,he⟩ := square_action hr q hk (Units.mk0 c hc)
  obtain ⟨L,hm,hL⟩ := transport_inner hr q hq hk a b hb
  exact ⟨L,hm,fun x => by rw [hL,he]; rfl⟩

end GI.Height.OuterBudget.Quad
