module

public import GIReduce.Vector.Affine.Principal.LayerRows

@[expose] public section

/-! # A nonvanishing intertwiner

Averaging proves existence. The machine will search a polynomial list of
elimination rows and will never enumerate the group.
-/

namespace GIE.Vectors

open GI GI.FiniteAlgebra Module

variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (a : LinearRight K G V) {W : Submodule K V}

theorem stable_of_le (h : ∀ g, W.map (a.act g) ≤ W) : a.Stable W := by
  intro g
  refine le_antisymm (h g) ?_
  intro v hv
  exact ⟨_,h g⁻¹ ⟨v,hv,rfl⟩,by rw [← a.act_mul,inv_mul_cancel,a.act_one]⟩

theorem nonzero_map [Finite G] (hp : (Nat.card G : K) ≠ 0)
    (h : a.Stable W) (w : V) (hw : w ∈ W) (hn : w ≠ 0) :
    ∃ T : End K V, (∀ x, T x ∈ W) ∧ T ∈ a.intertwiners ⊤ ∧ T w ≠ 0 := by
  let _ := Fintype.ofFinite G
  obtain ⟨R,hr⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  let P := W.subtype.comp R
  have fixes (v : V) (hv : v ∈ W) : P v = v :=
    congrArg W.subtype (LinearMap.congr_fun hr ⟨v,hv⟩)
  let T : End K V := ∑ g : G, (a.act g⁻¹).comp (P.comp (a.act g))
  have apply (v : V) : T v = ∑ g : G, a.act g⁻¹ (P (a.act g v)) := by
    unfold T
    rw [LinearMap.sum_apply]
    rfl
  refine ⟨T,?_,(a.intertwines_iff _ _).mpr ?_,?_⟩
  · intro v
    rw [apply]
    exact Submodule.sum_mem _ (fun g _ => (h g⁻¹).le ⟨_,(R (a.act g v)).property,rfl⟩)
  · intro u _
    ext v
    change a.act u (T v) = T (a.act u v)
    rw [apply,apply,map_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft u)
    intro g
    simp only [show Equiv.mulLeft u g = u*g from rfl,← a.act_mul,mul_inv_rev,inv_mul_cancel_right]
  · have he : T w = (Nat.card G : K) • w := by
      rw [apply]
      have eq (g : G) : a.act g⁻¹ (P (a.act g w)) = w := by
        rw [fixes _ ((h g).le ⟨w,hw,rfl⟩),← a.act_mul,mul_inv_cancel,a.act_one]
      simp only [eq,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,Nat.cast_smul_eq_nsmul]
    rw [he]
    exact smul_ne_zero hp hn

end GIE.Vectors
